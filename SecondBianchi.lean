/-
Copyright (c) 2026 Yusuf Ali-Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yusuf Ali-Khan
-/
module

public import CurvatureIdentities.CovariantDerivative

/-!

# The second Bianchi identity

The cyclic sum of the covariant derivatives of the Riemann tensor vanishes

## i. Overview

The proof is the Jacobi identity for the operators `∇_e`, `∇_c`, `∇_k` applied to a coordinate
vector field `∂_b`. By the commutator formula of `CovariantDerivative.lean` each
inner commutator is a curvature. Rewriting `[∇_e, R(∂_c, ∂_k)]` by the covariant derivative of the
`(1, 3)` tensor `R` leaves six terms in `∇_e ∂_c = Γ^f_{ec} ∂_f`, which cancel in pairs because the
connection is torsion free and the curvature is antisymmetric in its last two indices.

The third derivatives of the metric enter, so the metric is assumed to be of class `C³`.

## ii. Key results

- `CoordinateMetric.christoffel_contDiffAt` : regularity of the Christoffel symbols.
- `CoordinateMetric.riemannComp_differentiableAt` : the curvature of a `C³` metric is
  differentiable.
- `CoordinateMetric.covariantDeriv_jacobi` : the Jacobi identity on a coordinate vector field.
- `CoordinateMetric.second_bianchi` : the second Bianchi identity
  `∇_e R^a_{bck} + ∇_c R^a_{bke} + ∇_k R^a_{bec} = 0`.

## iii. Table of contents

- A. Regularity of the connection and the curvature
- B. The Jacobi identity on a coordinate vector field
- C. The second Bianchi identity

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]

-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime

namespace CoordinateMetric

/-!

## A. Regularity of the connection and the curvature

A metric of class `C^{n+1}` has an inverse of class `C^{n+1}` and Christoffel symbols of class
`C^n` in the interior of its regular domain.

-/

/-- The partial derivatives of a `C^{n+1}` scalar field are `C^n`. -/
lemma _root_.SpaceTime.deriv_contDiffAt {d n : ℕ} (μ : Fin 1 ⊕ Fin d) {f : SpaceTime d → ℝ}
    {x : SpaceTime d} (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (∂_ μ f) x :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

/-- The determinant of a matrix with `C^n` entries is `C^n`. -/
private lemma contDiffAt_det {d n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : SpaceTime d → Matrix ι ι ℝ} {x : SpaceTime d}
    (hM : ∀ a b, ContDiffAt ℝ n (fun y => M y a b) x) :
    ContDiffAt ℝ n (fun y => (M y).det) x := by
  simp_rw [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hM (σ i) i)

/-- The inverse metric components are as regular as the metric components. -/
lemma ginvComp_contDiffAt {d n : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, ContDiffAt ℝ n (fun y => C.gComp y i j) x)
    (a b : Fin 1 ⊕ Fin d) : ContDiffAt ℝ n (fun y => C.ginvComp y a b) x := by
  have hdet : (C.gMatrix x).det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse (C.gMatrix_mul_ginvMatrix (mem_of_mem_nhds hdom))).ne_zero
  have hM : ∀ i j, ContDiffAt ℝ n (fun y => C.gMatrix y i j) x := hg
  have hadj : ContDiffAt ℝ n (fun y => (C.gMatrix y).adjugate a b) x := by
    simp_rw [Matrix.adjugate_apply]
    refine contDiffAt_det fun r c => ?_
    by_cases h : r = b
    · subst h
      simpa only [Matrix.updateRow_self] using contDiffAt_const
    · simpa only [Matrix.updateRow_ne h] using hM r c
  refine (((contDiffAt_det hM).inv hdet).mul hadj).congr_of_eventuallyEq
    (Filter.Eventually.mono hdom fun y hy => ?_)
  have h := congrFun (congrFun (C.ginvMatrix_eq_inv hy) a) b
  simpa [Matrix.inv_def, Ring.inverse_eq_inv, ginvMatrix] using h

/-- The Christoffel symbols of a `C^{n+1}` metric are `C^n`. -/
lemma christoffel_contDiffAt {d n : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, ContDiffAt ℝ (n + 1) (fun y => C.gComp y i j) x)
    (k i j : Fin 1 ⊕ Fin d) : ContDiffAt ℝ n (fun y => C.christoffel y k i j) x := by
  simp only [christoffel_formula]
  refine contDiffAt_const.mul (ContDiffAt.sum fun l _ => ContDiffAt.mul ?_ ?_)
  · exact C.ginvComp_contDiffAt hdom (fun i j => (hg i j).of_le (by norm_cast; omega)) k l
  · exact ((deriv_contDiffAt i (hg j l)).add (deriv_contDiffAt j (hg i l))).sub
      (deriv_contDiffAt l (hg i j))

/-- The Riemann components of a `C³` metric are differentiable in the interior of its regular
domain. -/
lemma riemannComp_differentiableAt {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, ContDiffAt ℝ 3 (fun y => C.gComp y i j) x)
    (a b c k : Fin 1 ⊕ Fin d) : DifferentiableAt ℝ (fun y => C.riemannComp y a b c k) x := by
  have hΓ : ∀ i j l, ContDiffAt ℝ 2 (fun y => C.christoffel y i j l) x :=
    C.christoffel_contDiffAt (n := 2) hdom hg
  have hΓD : ∀ i j l, DifferentiableAt ℝ (fun y => C.christoffel y i j l) x :=
    fun i j l => (hΓ i j l).differentiableAt two_ne_zero
  simp only [riemannComp_formula]
  exact ((SpaceTime.deriv_differentiableAt c (hΓ a k b)).fun_sub
    (SpaceTime.deriv_differentiableAt k (hΓ a c b))).fun_add
    (DifferentiableAt.fun_sum fun l _ =>
      ((hΓD a c l).fun_mul (hΓD l k b)).fun_sub ((hΓD a k l).fun_mul (hΓD l c b)))

/-!

## B. The Jacobi identity on a coordinate vector field

The vector field `∇_c ∂_b` has the components `Γ^a_{cb}`, and `R(∂_c, ∂_k) ∂_b` has the components
`R^a_{bck}`.

-/

/-- The covariant derivative of vector fields is subtractive. -/
lemma covariantDerivOneZero_sub {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    {V W : SpaceTime d → Fin 1 ⊕ Fin d → ℝ} (hV : ∀ a, DifferentiableAt ℝ (fun y => V y a) x)
    (hW : ∀ a, DifferentiableAt ℝ (fun y => W y a) x) (c a : Fin 1 ⊕ Fin d) :
    C.covariantDerivOneZero (fun y b => V y b - W y b) x c a =
      C.covariantDerivOneZero V x c a - C.covariantDerivOneZero W x c a := by
  simp only [covariantDerivOneZero, SpaceTime.deriv_sub_at c (hV a) (hW a), mul_sub,
    Finset.sum_sub_distrib]
  ring

/-- The covariant derivative of the coordinate vector field `∂_b` is `∇_c ∂_b = Γ^a_{cb} ∂_a`. -/
lemma covariantDerivOneZero_coordinate {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (b c a : Fin 1 ⊕ Fin d) :
    C.covariantDerivOneZero (fun _ i => if i = b then 1 else 0) x c a = C.christoffel x a c b := by
  simp [covariantDerivOneZero, SpaceTime.deriv_const_at]

/-- The curvature as the commutator of covariant derivatives on a coordinate vector field:
`R^a_{bck} = ∇_c (∇_k ∂_b)^a - ∇_k (∇_c ∂_b)^a`. -/
lemma riemannComp_eq_commutator_coordinate {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (a b c k : Fin 1 ⊕ Fin d) :
    C.riemannComp x a b c k =
      C.covariantDerivOneZero (fun y i => C.christoffel y i k b) x c a
        - C.covariantDerivOneZero (fun y i => C.christoffel y i c b) x k a := by
  simp only [covariantDerivOneZero, riemannComp_formula, Finset.sum_sub_distrib]
  ring

/-- The covariant derivative of a vector field `∇_k ∂_b` is differentiable for a `C³` metric. -/
private lemma covariantDerivOneZero_christoffel_differentiableAt {d : ℕ} (C : CoordinateMetric d)
    {x : SpaceTime d} (hΓ : ∀ i j l, ContDiffAt ℝ 2 (fun y => C.christoffel y i j l) x)
    (b c k a : Fin 1 ⊕ Fin d) :
    DifferentiableAt ℝ
      (fun y => C.covariantDerivOneZero (fun z i => C.christoffel z i k b) y c a) x :=
  (SpaceTime.deriv_differentiableAt c (hΓ a k b)).fun_add
    (DifferentiableAt.fun_sum fun e _ => ((hΓ a c e).differentiableAt two_ne_zero).fun_mul
      ((hΓ e k b).differentiableAt two_ne_zero))

/-- One commutator `[∇_e, R(∂_c, ∂_k)] ∂_b`, written with third covariant derivatives of `∂_b`. -/
private lemma commutator_riemannComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, ContDiffAt ℝ 3 (fun y => C.gComp y i j) x)
    (a b e c k : Fin 1 ⊕ Fin d) :
    C.covariantDerivOneZero (fun y i => C.riemannComp y i b c k) x e a
        - ∑ f, C.riemannComp x a f c k * C.christoffel x f e b =
      (C.covariantDerivOneZero (fun y =>
          C.covariantDerivOneZero (fun z i => C.christoffel z i k b) y c) x e a
        - C.covariantDerivOneZero (fun y =>
          C.covariantDerivOneZero (fun z i => C.christoffel z i c b) y k) x e a)
      - (C.covariantDerivOneZero (fun y =>
          C.covariantDerivOneZero (fun z i => C.christoffel z i e b) y k) x c a
        - C.covariantDerivOneZero (fun y =>
          C.covariantDerivOneZero (fun z i => C.christoffel z i e b) y c) x k a) := by
  have hΓ : ∀ i j l, ContDiffAt ℝ 2 (fun y => C.christoffel y i j l) x :=
    C.christoffel_contDiffAt (n := 2) hdom hg
  have hg2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x :=
    fun i j => (hg i j).of_le (by norm_num)
  rw [C.covariantDerivOneZero_commutator hdom hg2 (V := fun y i => C.christoffel y i e b)
      (fun i => hΓ i e b) c k a,
    ← C.covariantDerivOneZero_sub (C.covariantDerivOneZero_christoffel_differentiableAt hΓ b c k)
      (C.covariantDerivOneZero_christoffel_differentiableAt hΓ b k c)]
  simp only [C.riemannComp_eq_commutator_coordinate _ _ b c k]

/-- The Jacobi identity for `∇_e`, `∇_c` and `∇_k` on the coordinate vector field `∂_b`: the cyclic
sum of `[∇_e, R(∂_c, ∂_k)] ∂_b` vanishes. -/
lemma covariantDeriv_jacobi {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, ContDiffAt ℝ 3 (fun y => C.gComp y i j) x)
    (a b e c k : Fin 1 ⊕ Fin d) :
    (C.covariantDerivOneZero (fun y i => C.riemannComp y i b c k) x e a
        - ∑ f, C.riemannComp x a f c k * C.christoffel x f e b)
      + (C.covariantDerivOneZero (fun y i => C.riemannComp y i b k e) x c a
        - ∑ f, C.riemannComp x a f k e * C.christoffel x f c b)
      + (C.covariantDerivOneZero (fun y i => C.riemannComp y i b e c) x k a
        - ∑ f, C.riemannComp x a f e c * C.christoffel x f k b) = 0 := by
  rw [C.commutator_riemannComp hdom hg, C.commutator_riemannComp hdom hg,
    C.commutator_riemannComp hdom hg]
  ring

/-!

## C. The second Bianchi identity

-/

/-- The covariant derivative of the curvature is antisymmetric in the last two indices of the
curvature: `∇_e R^a_{bck} = -∇_e R^a_{bkc}`. -/
lemma covariantDerivOneThree_riemannComp_skew_last {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (e a b c k : Fin 1 ⊕ Fin d) :
    C.covariantDerivOneThree C.riemannComp x e a b c k =
      -C.covariantDerivOneThree C.riemannComp x e a b k c := by
  have hsum : ∀ w S S' : Fin 1 ⊕ Fin d → ℝ, (∀ f, S f = -S' f) →
      (∑ f, w f * S f) = -∑ f, w f * S' f := fun w S S' h => by
    simp only [h, mul_neg, Finset.sum_neg_distrib]
  have hfun : (fun y => C.riemannComp y a b c k) = fun y => -C.riemannComp y a b k c :=
    funext fun y => C.riemannComp_skew_last y a b c k
  simp only [covariantDerivOneThree]
  rw [hfun, SpaceTime.deriv_neg_at,
    hsum _ _ _ fun f => C.riemannComp_skew_last x f b c k,
    hsum _ _ _ fun f => C.riemannComp_skew_last x a f c k,
    hsum _ _ _ fun f => C.riemannComp_skew_last x a b f k,
    hsum _ _ _ fun f => C.riemannComp_skew_last x a b c f]
  ring

/-- The covariant derivative of the curvature in terms of the commutator `[∇_e, R(∂_c, ∂_k)] ∂_b`:
the two remaining terms are `R(∇_e ∂_c, ∂_k) ∂_b` and `R(∂_c, ∇_e ∂_k) ∂_b`. -/
private lemma covariantDerivOneThree_riemannComp {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (a b e c k : Fin 1 ⊕ Fin d) :
    C.covariantDerivOneThree C.riemannComp x e a b c k =
      (C.covariantDerivOneZero (fun y i => C.riemannComp y i b c k) x e a
        - ∑ f, C.riemannComp x a f c k * C.christoffel x f e b)
      - ∑ f, C.christoffel x f e c * C.riemannComp x a b f k
      - ∑ f, C.christoffel x f e k * C.riemannComp x a b c f := by
  simp only [covariantDerivOneThree, covariantDerivOneZero, mul_comm (C.riemannComp x a _ c k)]

/-- By symmetry of the connection and antisymmetry of the curvature,
`R(∂_k, ∇_c ∂_e) = -R(∇_e ∂_c, ∂_k)`. -/
private lemma sum_christoffel_riemannComp_swap {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (a b e c k : Fin 1 ⊕ Fin d) :
    (∑ f, C.christoffel x f c e * C.riemannComp x a b k f) =
      -∑ f, C.christoffel x f e c * C.riemannComp x a b f k := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [C.christoffel_symm x f c e, C.riemannComp_skew_last x a b k f]
  ring

/-- The second Bianchi identity for a `C³` metric:
`∇_e R^a_{bck} + ∇_c R^a_{bke} + ∇_k R^a_{bec} = 0`. -/
theorem second_bianchi {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, ContDiffAt ℝ 3 (fun y => C.gComp y i j) x)
    (a b e c k : Fin 1 ⊕ Fin d) :
    C.covariantDerivOneThree C.riemannComp x e a b c k
      + C.covariantDerivOneThree C.riemannComp x c a b k e
      + C.covariantDerivOneThree C.riemannComp x k a b e c = 0 := by
  have hJ := C.covariantDeriv_jacobi hdom hg a b e c k
  have h1 := C.sum_christoffel_riemannComp_swap x a b e c k
  have h2 := C.sum_christoffel_riemannComp_swap x a b c k e
  have h3 := C.sum_christoffel_riemannComp_swap x a b k e c
  rw [covariantDerivOneThree_riemannComp, covariantDerivOneThree_riemannComp,
    covariantDerivOneThree_riemannComp]
  linear_combination hJ - h1 - h2 - h3

end CoordinateMetric

end GeneralRelativity
