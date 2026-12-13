import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Two six-Bessel moments over fields of periods with solvable monodromy

This file proves algebraic parts of the conditional argument. The comparison
theorems and the arithmetic realizations enter as explicit hypotheses.
-/

namespace BesselPeriods

open Matrix MvPolynomial
open scoped MatrixGroups

noncomputable section

abbrev Alg := ↥(algebraicClosure ℚ ℂ)

section DerivedSeries

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- A surjection onto a perfect group stays surjective on the kernel of any
homomorphism to a solvable group. -/
theorem lift_on_solvable_kernel (left : G →* H) (right : G →* K)
    (hsurj : Function.Surjective left) (hperfect : commutator H = ⊤)
    [Group.IsSolvable K] (h : H) : ∃ g, left g = h ∧ right g = 1 := by
  have htop (n : ℕ) : derivedSeries H n = ⊤ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [derivedSeries_succ, ih]; exact hperfect
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := K)
  have hh : h ∈ (derivedSeries G n).map left := by
    rw [map_derivedSeries_eq hsurj, htop]
    exact Subgroup.mem_top _
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hh
  have hr : right g ∈ derivedSeries K n :=
    map_derivedSeries_le_derivedSeries right n (Subgroup.mem_map_of_mem right hg)
  rw [hn, Subgroup.mem_bot] at hr
  exact ⟨g, rfl, hr⟩

end DerivedSeries

section RelativeColumn

variable {F : Type*} [Field F] [Algebra F ℂ]

/-- A nonzero column has a complement making a determinant-one matrix. -/
theorem column_completion (x : Fin 2 → ℂ) (hx : x ≠ 0) :
    ∃ g : SL(2, ℂ), (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0] = x := by
  by_cases h₀ : x 0 = 0
  · have h₁ : x 1 ≠ 0 := by
      intro h
      apply hx
      funext i
      fin_cases i <;> assumption
    refine ⟨⟨!![x 0, -(x 1)⁻¹; x 1, 0], ?_⟩, ?_⟩
    · simp [det_fin_two_of, h₁]
    · ext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨⟨!![x 0, 0; x 1, (x 0)⁻¹], ?_⟩, ?_⟩
    · simp [det_fin_two_of, h₀]
    · ext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The determinant-one action is transitive on the nonzero columns. -/
theorem column_orbit (x y : Fin 2 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : SL(2, ℂ), (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x = y := by
  obtain ⟨gₓ, hgₓ⟩ := column_completion x hx
  obtain ⟨gᵧ, hgᵧ⟩ := column_completion y hy
  refine ⟨gᵧ * gₓ⁻¹, ?_⟩
  rw [← hgₓ, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel_right, hgᵧ]

/-- Polynomials over the coefficient field whose values vanish on a grid
with infinitely many values in each coordinate are zero. -/
theorem polynomial_eq_zero_on_grid {ι : Type*}
    (grid : ι → Set ℂ) (hinf : ∀ i, (grid i).Infinite)
    (p : MvPolynomial ι F)
    (h : ∀ x : ι → ℂ, (∀ i, x i ∈ grid i) → aeval x p = 0) : p = 0 := by
  apply MvPolynomial.map_injective (algebraMap F ℂ) (algebraMap F ℂ).injective
  rw [map_zero]
  apply MvPolynomial.funext_set grid hinf
  intro x hx
  rw [map_zero, ← MvPolynomial.eval₂_eq_eval_map]
  exact h x (fun i => hx i (Set.mem_univ _))

/-- The determinant-one part of a joint modular and auxiliary monodromy group.
The first projection is onto and the auxiliary target is solvable. -/
structure JointMonodromy where
  Γ : Type
  K : Type
  [groupΓ : Group Γ]
  [groupK : Group K]
  [solvable : Group.IsSolvable K]
  left : Γ →* SL(2, ℂ)
  right : Γ →* K
  onto : Function.Surjective left

attribute [instance] JointMonodromy.groupΓ JointMonodromy.groupK JointMonodromy.solvable

/-- Specialization of the period orbit input after clearing denominators.
Each relation can use a different finite auxiliary system for its coefficients.
The identity in the auxiliary projection fixes those coefficients. -/
def RelativeOrbitBound (x : Fin 2 → ℂ) : Prop :=
  ∀ p : MvPolynomial (Fin 2) F, aeval x p = 0 → ∃ M : JointMonodromy,
    ∀ g : M.Γ, M.right g = 1 →
      aeval ((M.left g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x) p = 0

theorem independent_column (x : Fin 2 → ℂ) (hx : x ≠ 0)
    (horbit : RelativeOrbitBound (F := F) x) :
    AlgebraicIndependent F x := by
  rw [algebraicIndependent_iff]
  intro p hp
  obtain ⟨M, hM⟩ := horbit p hp
  let grid : Fin 2 → Set ℂ := fun _ => {0}ᶜ
  apply polynomial_eq_zero_on_grid grid (fun _ => (Set.finite_singleton (0 : ℂ)).infinite_compl)
  intro y hy
  have hy₀ : y ≠ 0 := by
    intro he
    exact hy 0 (by simp [he])
  obtain ⟨s, hs⟩ := column_orbit x y hx hy₀
  have hperfect : commutator (SL(2, ℂ)) = ⊤ :=
    SL2.commutator_eq_top (a := (2 : ℂ)) (by norm_num) (by norm_num)
  obtain ⟨g, hg, hg₁⟩ := lift_on_solvable_kernel M.left M.right M.onto hperfect s
  simpa only [hg, hs] using hM g hg₁

end RelativeColumn

/-- A size-preserving change of generators transports independence when the
old tuple is contained in the algebra generated by the new one. -/
theorem independent_of_generating {F : Type*} [Field F] [Algebra F ℂ] {n : ℕ}
    (x y : Fin n → ℂ) (hy : AlgebraicIndependent F y)
    (hm : ∀ i, y i ∈ Algebra.adjoin F (Set.range x)) : AlgebraicIndependent F x := by
  let S := Algebra.adjoin F (Set.range x)
  let u : Fin n → S := fun i => ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let v : Fin n → S := fun i => ⟨y i, hm i⟩
  have hv : AlgebraicIndependent F v := AlgebraicIndependent.of_comp S.val hy
  have htop : Algebra.adjoin F (Set.range u) = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [← Algebra.adjoin_image, ← Set.range_comp, Algebra.map_top]
    exact (Subalgebra.range_val S).symm
  have : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range u)) S := by
    constructor
    intro z
    have hz : z ∈ Algebra.adjoin F (Set.range u) := by rw [htop]; trivial
    exact isAlgebraic_algebraMap (⟨z, hz⟩ : Algebra.adjoin F (Set.range u))
  have hu := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite
    F u hv.cardinalMk_le_trdeg).1
  exact hu.map' (f := S.val) Subtype.val_injective

/-! ## The two Bessel moments and the modular period column -/

/-- The order-zero modified Bessel I function, by its real integral formula. -/
def besselI₀ (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..Real.pi, Real.exp (t * Real.cos s)) / Real.pi

/-- The order-zero modified Bessel K function, used at positive arguments. -/
def besselK₀ (t : ℝ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), Real.exp (-t * Real.cosh s)

def momentA : ℂ :=
  ((∫ t in Set.Ioi (0 : ℝ), t * besselI₀ t * besselK₀ t ^ 5) : ℝ)

def momentB : ℂ :=
  ((∫ t in Set.Ioi (0 : ℝ), t * besselI₀ t ^ 2 * besselK₀ t ^ 4) : ℝ)

abbrev piC : ℂ := Real.pi

def theta : ℂ := 2 * piC * Complex.I

def modularColumn : Fin 2 → ℂ :=
  ![8 * momentB, 4 * Complex.I * momentA / piC]

theorem imaginary_unit_mem (S : IntermediateField Alg ℂ) : Complex.I ∈ S := by
  have hI : Complex.I ∈ algebraicClosure ℚ ℂ := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact isAlgebraic_one.neg
  exact S.algebraMap_mem (⟨Complex.I, hI⟩ : Alg)

theorem independent_moments_of_column (S : IntermediateField Alg ℂ)
    (hpi : piC ∈ S) (h : AlgebraicIndependent S modularColumn) :
    AlgebraicIndependent S ![momentA, momentB] := by
  let x : Fin 2 → ℂ := ![momentA, momentB]
  let R := Algebra.adjoin S (Set.range x)
  have hA : momentA ∈ R := Algebra.subset_adjoin (Set.mem_range_self (f := x) 0)
  have hB : momentB ∈ R := Algebra.subset_adjoin (Set.mem_range_self (f := x) 1)
  have coeff (a : ℂ) (ha : a ∈ S) : a ∈ R := R.algebraMap_mem (⟨a, ha⟩ : S)
  apply independent_of_generating x modularColumn h
  intro i
  fin_cases i
  · exact R.mul_mem (by simp) hB
  · exact R.mul_mem
      (R.mul_mem (R.mul_mem (by simp) (coeff _ (imaginary_unit_mem S))) hA)
      (coeff _ (S.inv_mem hpi))

theorem relative_independence (S : IntermediateField Alg ℂ)
    (hpi : piC ∈ S) (hcol : modularColumn ≠ 0)
    (horbit : RelativeOrbitBound (F := S) modularColumn) :
    AlgebraicIndependent S ![momentA, momentB] :=
  independent_moments_of_column S hpi (independent_column _ hcol horbit)

/-! ## The diagonal Tate period and the two auxiliary periods -/

def catalan : ℂ :=
  ((∑' j : ℕ, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1) ^ 2) : ℝ)

def zetaThree : ℂ := ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) ^ 3)

def auxConstants : Fin 3 → ℂ := ![piC, catalan, zetaThree]

def auxPeriods : Fin 3 → ℂ :=
  ![theta, -(piC ^ 2) / 48 + Complex.I * catalan,
    -(3 / 32 : ℂ) * zetaThree + Complex.I * piC ^ 3 / 32]

/-- The two-weight case of the interpolation argument for the translation
subgroup. A linear subspace stable under two distinct diagonal weights and
with nonzero projections on both coordinates is the entire translation space. -/
theorem full_translation_space (U : Submodule ℂ (Fin 2 → ℂ))
    (weights : Fin 2 → ℂ) (hdistinct : Function.Injective weights)
    (hstable : ∀ x ∈ U, (fun i => weights i * x i) ∈ U)
    (hproj : ∀ i, ∃ x ∈ U, x i ≠ 0) : U = ⊤ := by
  have axis (i j : Fin 2) (hij : i ≠ j) (a : ℂ) : Pi.single i a ∈ U := by
    obtain ⟨x, hx, hxi⟩ := hproj i
    let y : Fin 2 → ℂ := (fun k => weights k * x k) - weights j • x
    have hy : y ∈ U := U.sub_mem (hstable x hx) (U.smul_mem _ hx)
    have hyi : y i = (weights i - weights j) * x i := by
      simp [y, sub_mul]
    have hne : y i ≠ 0 := by
      rw [hyi]
      exact mul_ne_zero (sub_ne_zero.mpr (hdistinct.ne hij)) hxi
    have haxis : (a / y i) • y = Pi.single i a := by
      ext k
      by_cases hk : k = i
      · subst k
        simp [hne]
      · have hkj : k = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
        subst k
        simp [y, hk]
    exact haxis ▸ U.smul_mem _ hy
  apply top_unique
  intro x _
  have hx : Pi.single (0 : Fin 2) (x 0) + Pi.single 1 (x 1) = x := by
    ext i
    fin_cases i <;> simp
  rw [← hx]
  exact U.add_mem (axis 0 1 (by decide) (x 0)) (axis 1 0 (by decide) (x 1))

/-- The orbit statement on the simultaneous two-extension comparison matrix,
after supplying the affine monodromy closure and the special-value identities. -/
def AuxiliaryOrbitBound : Prop :=
  ∀ p : MvPolynomial (Fin 3) Alg, aeval auxPeriods p = 0 →
    ∀ t u v : ℂ, t ≠ 0 →
    aeval ![t * theta, auxPeriods 1 + u * theta ^ 2,
      auxPeriods 2 + v * theta ^ 3] p = 0

theorem independent_aux_periods (horbit : AuxiliaryOrbitBound) :
    AlgebraicIndependent Alg auxPeriods := by
  have hπ : piC ≠ 0 := by
    change (Real.pi : ℂ) ≠ 0
    exact_mod_cast Real.pi_ne_zero
  have hθ : theta ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero
  rw [algebraicIndependent_iff]
  intro p hp
  let grid : Fin 3 → Set ℂ := fun _ => {0}ᶜ
  apply polynomial_eq_zero_on_grid grid (fun _ => (Set.finite_singleton (0 : ℂ)).infinite_compl)
  intro x hx
  have hx₀ : x 0 ≠ 0 := hx 0
  have he := horbit p hp (x 0 / theta) ((x 1 - auxPeriods 1) / theta ^ 2)
    ((x 2 - auxPeriods 2) / theta ^ 3) (div_ne_zero hx₀ hθ)
  have eq : ![x 0 / theta * theta,
      auxPeriods 1 + (x 1 - auxPeriods 1) / theta ^ 2 * theta ^ 2,
      auxPeriods 2 + (x 2 - auxPeriods 2) / theta ^ 3 * theta ^ 3] = x := by
    funext i
    fin_cases i <;> simp [hθ]
  rwa [eq] at he

theorem independent_aux_constants (horbit : AuxiliaryOrbitBound) :
    AlgebraicIndependent Alg auxConstants := by
  let S := Algebra.adjoin Alg (Set.range auxConstants)
  have hpi : piC ∈ S := Algebra.subset_adjoin (Set.mem_range_self (f := auxConstants) 0)
  have hG : catalan ∈ S := Algebra.subset_adjoin (Set.mem_range_self (f := auxConstants) 1)
  have hz : zetaThree ∈ S := Algebra.subset_adjoin (Set.mem_range_self (f := auxConstants) 2)
  have hI : Complex.I ∈ S := by
    have h : Complex.I ∈ algebraicClosure ℚ ℂ := by
      apply mem_algebraicClosure_iff.mpr
      apply IsAlgebraic.of_pow (n := 2) (by decide)
      rw [Complex.I_sq]
      exact isAlgebraic_one.neg
    exact S.algebraMap_mem (⟨Complex.I, h⟩ : Alg)
  have hinv (n : ℕ) : (n : ℂ)⁻¹ ∈ S := by
    simpa only [map_inv₀, map_natCast] using S.algebraMap_mem ((n : Alg)⁻¹)
  apply independent_of_generating auxConstants auxPeriods (independent_aux_periods horbit)
  intro i
  fin_cases i
  · exact S.mul_mem (S.mul_mem (by simp) hpi) hI
  · change auxPeriods 1 ∈ S
    rw [show auxPeriods 1 = -(piC ^ 2) * (48 : ℂ)⁻¹ + Complex.I * catalan by
      simp [auxPeriods, div_eq_mul_inv]]
    exact S.add_mem (S.mul_mem (S.neg_mem (S.pow_mem hpi 2)) (hinv 48)) (S.mul_mem hI hG)
  · change auxPeriods 2 ∈ S
    rw [show auxPeriods 2 = -(3 : ℂ) * (32 : ℂ)⁻¹ * zetaThree +
        Complex.I * piC ^ 3 * (32 : ℂ)⁻¹ by simp [auxPeriods, div_eq_mul_inv]]
    exact S.add_mem (S.mul_mem (S.mul_mem (S.neg_mem (by simp)) (hinv 32)) hz)
      (S.mul_mem (S.mul_mem hI (S.pow_mem hpi 3)) (hinv 32))

/-- Joint independence of π and the moments. The transcendence of π over
the algebraic numbers is supplied as a classical input. -/
theorem independent_three (S : IntermediateField Alg ℂ) (hpi : piC ∈ S)
    (htrans : Transcendental Alg piC) (hrel : AlgebraicIndependent S ![momentA, momentB]) :
    AlgebraicIndependent Alg (Sum.elim ![momentA, momentB] (fun _ : Unit => piC)) := by
  have h : AlgebraicIndependent Alg (fun _ : Unit => piC) :=
    algebraicIndependent_unique_type_iff.mpr htrans
  apply h.sumElim_of_tower _ hrel
  rintro _ ⟨_, rfl⟩
  exact ⟨⟨piC, hpi⟩, rfl⟩

/-- The three-number assertion using only the relative orbit input and the
classical transcendence of π. -/
theorem independent_three_of_orbit (S : IntermediateField Alg ℂ)
    (hpi : piC ∈ S) (htrans : Transcendental Alg piC) (hcol : modularColumn ≠ 0)
    (horbit : RelativeOrbitBound (F := S) modularColumn) :
    AlgebraicIndependent Alg (Sum.elim ![momentA, momentB] (fun _ : Unit => piC)) :=
  independent_three S hpi htrans (relative_independence S hpi hcol horbit)

/-- Joint independence of the five constants, conditional on the relative
modular-column and the mixed-Tate affine-orbit inputs. The sum indexing
lists the two Bessel moments followed by π, Catalan's constant and ζ(3). -/
theorem independent_five (S : IntermediateField Alg ℂ)
    (haux : ∀ i, auxConstants i ∈ S)
    (horbit : AuxiliaryOrbitBound) (hrel : AlgebraicIndependent S ![momentA, momentB]) :
    AlgebraicIndependent Alg (Sum.elim ![momentA, momentB] auxConstants) := by
  apply (independent_aux_constants horbit).sumElim_of_tower _ hrel
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨auxConstants i, haux i⟩, rfl⟩

/-- The five-number assertion with both orbit inputs exposed in its signature. -/
theorem independent_five_of_orbits (S : IntermediateField Alg ℂ)
    (haux : ∀ i, auxConstants i ∈ S) (hauxOrbit : AuxiliaryOrbitBound)
    (hcol : modularColumn ≠ 0)
    (horbit : RelativeOrbitBound (F := S) modularColumn) :
    AlgebraicIndependent Alg (Sum.elim ![momentA, momentB] auxConstants) :=
  independent_five S haux hauxOrbit (relative_independence S (haux 0) hcol horbit)

end

end BesselPeriods

#print axioms BesselPeriods.lift_on_solvable_kernel
#print axioms BesselPeriods.independent_column
#print axioms BesselPeriods.full_translation_space
#print axioms BesselPeriods.relative_independence
#print axioms BesselPeriods.independent_three_of_orbit
#print axioms BesselPeriods.independent_five_of_orbits
