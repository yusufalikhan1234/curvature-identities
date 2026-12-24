/-
Copyright (c) 2026 Yusuf Ali-Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yusuf Ali-Khan
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.RicciScalar
public import CurvatureIdentities.SecondBianchi

/-!

# The contracted Bianchi identity

The divergence of the Ricci tensor is half the gradient of the Ricci scalar

## i. Overview

The inverse metric is parallel, `∇_c g^{ab} = 0`, so raising an index and contracting with the
inverse metric commute with the covariant derivative. Contracting the second Bianchi identity once
then gives `∇_a R^a_{bck} - ∇_c Ric_{bk} + ∇_k Ric_{bc} = 0`. Contracting again with `g^{bc}` gives
the contracted Bianchi identity `∇^a Ric_{ab} = (1/2) ∂_b R`.

## ii. Key results

- `CoordinateMetric.inverse_metric_compatibility` : the inverse metric is parallel.
- `CoordinateMetric.covariantDerivOneOne_raise`, `CoordinateMetric.deriv_contract_ginvComp`,
  `CoordinateMetric.covariantDerivOneOne_contract`,
  `CoordinateMetric.sum_covariantDerivOneThree` : commutation with raising and contraction.
- `CoordinateMetric.covariantDivergence` : the divergence `∇^a T_{ab}` of a `(0, 2)` field.
- `CoordinateMetric.sum_ginvComp_mul_riemannComp` : `g^{bc} R^a_{bck} = -g^{ae} Ric_{ek}`.
- `CoordinateMetric.contracted_bianchi` : `∇^a Ric_{ab} = (1/2) ∂_b R`.

## iii. Table of contents

- A. The inverse metric is parallel
- B. Commutation with raising and contraction
- C. Contractions of the curvature
- D. The contracted Bianchi identity

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]

-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime

namespace CoordinateMetric

/-!

## A. The inverse metric is parallel

-/

/-- The inverse metric is parallel, `∇_c g^{ab} = 0`, written as a formula for the partial
derivative: `∂_c g^{ab} = -Γ^a_{ce} g^{eb} - Γ^b_{ce} g^{ae}`. -/
lemma inverse_metric_compatibility {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, DifferentiableAt ℝ (fun y => C.gComp y i j) x)
    (c a b : Fin 1 ⊕ Fin d) :
    ∂_ c (fun y => C.ginvComp y a b) x =
      -(∑ e, C.christoffel x a c e * C.ginvComp x e b)
        - ∑ e, C.christoffel x b c e * C.ginvComp x a e := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  let A : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ := Matrix.of fun i j => C.christoffel x i c j
  let D : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
    Matrix.of fun i j => ∂_ c (fun y => C.gComp y i j) x
  have hD : D = A.transpose * C.gMatrix x + C.gMatrix x * A := by
    ext i j
    simp only [D, A, gMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, C.metric_compatibility hx c i j]
    exact congrArg _ (Finset.sum_congr rfl fun e _ => mul_comm _ _)
  have hG : C.ginvMatrix x * D * C.ginvMatrix x =
      A * C.ginvMatrix x + C.ginvMatrix x * A.transpose := by
    rw [hD, mul_add, add_mul, ← mul_assoc (C.ginvMatrix x) (C.gMatrix x) A,
      C.ginvMatrix_mul_gMatrix hx, one_mul, ← mul_assoc, mul_assoc _ (C.gMatrix x),
      C.gMatrix_mul_ginvMatrix hx, mul_one, add_comm]
  have hab := congrFun (congrFun hG a) b
  simp only [D, A, ginvMatrix, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.transpose_apply, Finset.sum_mul] at hab
  rw [C.deriv_ginvComp hdom hg, Finset.sum_comm]
  have h1 : (∑ n, ∑ r, C.ginvComp x a r * C.ginvComp x n b * ∂_ c (fun y => C.gComp y r n) x) =
      ∑ n, ∑ r, C.ginvComp x a r * ∂_ c (fun y => C.gComp y r n) x * C.ginvComp x n b :=
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun r _ => by ring
  have h2 : (∑ e, C.christoffel x b c e * C.ginvComp x a e) =
      ∑ e, C.ginvComp x a e * C.christoffel x b c e :=
    Finset.sum_congr rfl fun e _ => mul_comm _ _
  rw [h1, hab, h2]
  ring

/-!

## B. Commutation with raising and contraction

In each proof the connection terms on a contracted index pair cancel after exchanging the names of
two summation indices.

-/

/-- The covariant derivative of a field of type `(1, 1)` at a point depends only on the field near
it. -/
lemma covariantDerivOneOne_congr {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    {S T : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ} (h : ∀ᶠ y in nhds x, S y = T y)
    (c a b : Fin 1 ⊕ Fin d) :
    C.covariantDerivOneOne S x c a b = C.covariantDerivOneOne T x c a b := by
  rw [covariantDerivOneOne, covariantDerivOneOne, h.self_of_nhds,
    SpaceTime.deriv_congr_nhds c (h.mono fun y hy => congrFun (congrFun hy a) b)]

/-- The covariant derivative of a field of type `(1, 1)` commutes with negation. -/
lemma covariantDerivOneOne_neg {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (T : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) (c a b : Fin 1 ⊕ Fin d) :
    C.covariantDerivOneOne (fun y i j => -T y i j) x c a b = -C.covariantDerivOneOne T x c a b := by
  simp only [covariantDerivOneOne, SpaceTime.deriv_neg_at, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Exchange of the first and third summation index. -/
private lemma sum_swap_outer {ι : Type*} [Fintype ι] (F : ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ f, F a b f) = ∑ a, ∑ b, ∑ f, F f b a := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun a b => ∑ f, F f b a)]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- Exchange of the second and third summation index. -/
private lemma sum_swap_inner {ι : Type*} [Fintype ι] (F : ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ f, F a b f) = ∑ a, ∑ b, ∑ f, F a f b :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Raising an index commutes with the covariant derivative:
`∇_c (g^{ae} T_{eb}) = g^{ae} ∇_c T_{eb}`. -/
lemma covariantDerivOneOne_raise {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, DifferentiableAt ℝ (fun y => C.gComp y i j) x)
    {T : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ}
    (hT : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x) (c a b : Fin 1 ⊕ Fin d) :
    C.covariantDerivOneOne (fun y i j => ∑ e, C.ginvComp y i e * T y e j) x c a b =
      ∑ e, C.ginvComp x a e * C.covariantDerivZeroTwo T x c e b := by
  simp only [covariantDerivOneOne, covariantDerivZeroTwo]
  rw [SpaceTime.deriv_sum_mul_at c (fun e => C.ginvComp_differentiableAt hdom hg a e)
    fun e => hT e b]
  simp only [C.inverse_metric_compatibility hdom hg, sub_mul, neg_mul, mul_sub, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have h1 : (∑ e, ∑ f, C.christoffel x a c f * C.ginvComp x f e * T x e b) =
      ∑ f, ∑ e, C.christoffel x a c f * (C.ginvComp x f e * T x e b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => by ring
  have h2 : (∑ e, ∑ f, C.christoffel x e c f * C.ginvComp x a f * T x e b) =
      ∑ f, ∑ e, C.ginvComp x a f * (C.christoffel x e c f * T x e b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => by ring
  have h3 : (∑ f, ∑ e, C.christoffel x f c b * (C.ginvComp x a e * T x e f)) =
      ∑ e, ∑ f, C.ginvComp x a e * (C.christoffel x f c b * T x e f) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => by ring
  rw [h1, h2, h3]
  ring

/-- The derivative of a double contraction with the inverse metric. -/
private lemma deriv_sum_ginvComp_mul {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, DifferentiableAt ℝ (fun y => C.gComp y i j) x)
    {T : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ}
    (hT : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x) (c : Fin 1 ⊕ Fin d) :
    ∂_ c (fun y => ∑ a, ∑ b, C.ginvComp y a b * T y a b) x =
      ∑ a, ∑ b, C.ginvComp x a b * (∂_ c (fun y => T y a b) x
        - ∑ f, C.christoffel x f c a * T x f b - ∑ f, C.christoffel x f c b * T x a f) := by
  have hG := C.ginvComp_differentiableAt hdom hg
  rw [SpaceTime.deriv_sum_at c (fun a y => ∑ b, C.ginvComp y a b * T y a b)
    fun a => DifferentiableAt.fun_sum fun b _ => (hG a b).fun_mul (hT a b)]
  simp only [SpaceTime.deriv_sum_mul_at c (hG _) (hT _), C.inverse_metric_compatibility hdom hg,
    sub_mul, neg_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [sum_swap_outer fun a b f => C.christoffel x a c f * C.ginvComp x f b * T x a b,
    sum_swap_inner fun a b f => C.christoffel x b c f * C.ginvComp x a f * T x a b]
  have h1 : (∑ a, ∑ b, ∑ f, C.christoffel x f c a * C.ginvComp x a b * T x f b) =
      ∑ a, ∑ b, ∑ f, C.ginvComp x a b * (C.christoffel x f c a * T x f b) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun f _ => by ring
  have h2 : (∑ a, ∑ b, ∑ f, C.christoffel x f c b * C.ginvComp x a b * T x a f) =
      ∑ a, ∑ b, ∑ f, C.ginvComp x a b * (C.christoffel x f c b * T x a f) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun f _ => by ring
  rw [h1, h2]
  ring

/-- Full contraction with the inverse metric commutes with the covariant derivative:
`∂_c (g^{ab} T_{ab}) = g^{ab} ∇_c T_{ab}`. -/
lemma deriv_contract_ginvComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, DifferentiableAt ℝ (fun y => C.gComp y i j) x)
    {T : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ}
    (hT : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x) (c : Fin 1 ⊕ Fin d) :
    ∂_ c (fun y => ∑ a, ∑ b, C.ginvComp y a b * T y a b) x =
      ∑ a, ∑ b, C.ginvComp x a b * C.covariantDerivZeroTwo T x c a b :=
  C.deriv_sum_ginvComp_mul hdom hg hT c

/-- Contracting the first two lower indices of a field of type `(1, 3)` with the inverse metric
commutes with the covariant derivative: `∇_e (g^{bc} T^a_{bck}) = g^{bc} ∇_e T^a_{bck}`. -/
lemma covariantDerivOneOne_contract {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, DifferentiableAt ℝ (fun y => C.gComp y i j) x)
    {T : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ}
    (hT : ∀ i j k l, DifferentiableAt ℝ (fun y => T y i j k l) x) (e a k : Fin 1 ⊕ Fin d) :
    C.covariantDerivOneOne (fun y i j => ∑ b, ∑ c, C.ginvComp y b c * T y i b c j) x e a k =
      ∑ b, ∑ c, C.ginvComp x b c * C.covariantDerivOneThree T x e a b c k := by
  have hpull : ∀ (w : Fin 1 ⊕ Fin d → ℝ) (S : Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ),
      (∑ f, w f * ∑ b, ∑ c, C.ginvComp x b c * S f b c) =
        ∑ b, ∑ c, C.ginvComp x b c * ∑ f, w f * S f b c := by
    intro w S
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun f _ => by ring
  simp only [covariantDerivOneOne, covariantDerivOneThree]
  rw [C.deriv_sum_ginvComp_mul hdom hg (T := fun y b c => T y a b c k) (fun b c => hT a b c k) e,
    hpull (fun f => C.christoffel x a e f) fun f b c => T x f b c k,
    hpull (fun f => C.christoffel x f e k) fun f b c => T x a b c f]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

/-- Contracting the upper index of a field of type `(1, 3)` with its second lower index commutes
with the covariant derivative: `∑ a, ∇_e T^a_{bak} = ∇_e (∑ a, T^a_{bak})`. -/
lemma sum_covariantDerivOneThree {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    {T : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ}
    (hT : ∀ i j k l, DifferentiableAt ℝ (fun y => T y i j k l) x) (e b k : Fin 1 ⊕ Fin d) :
    (∑ a, C.covariantDerivOneThree T x e a b a k) =
      C.covariantDerivZeroTwo (fun y i j => ∑ a, T y a i a j) x e b k := by
  simp only [covariantDerivOneThree, covariantDerivZeroTwo, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]
  rw [SpaceTime.deriv_sum_at e (fun a y => T y a b a k) fun a => hT a b a k,
    Finset.sum_comm (f := fun a f => C.christoffel x a e f * T x f b a k),
    Finset.sum_comm (f := fun a f => C.christoffel x f e b * T x a f a k),
    Finset.sum_comm (f := fun a f => C.christoffel x f e k * T x a b a f)]
  ring

/-!

## C. Contractions of the curvature

-/

/-- The contraction of the first two lower indices of the curvature:
`g^{bc} R^a_{bck} = -g^{ae} Ric_{ek}`. -/
lemma sum_ginvComp_mul_riemannComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    (a k : Fin 1 ⊕ Fin d) :
    (∑ b, ∑ c, C.ginvComp x b c * C.riemannComp x a b c k) =
      -∑ e, C.ginvComp x a e * C.ricciComp x e k := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  have hterm : ∀ b c e, C.ginvComp x b c * (C.ginvComp x a e * C.covariantRiemannComp x e b c k) =
      -(C.ginvComp x a e * (C.ginvComp x b c * C.covariantRiemannComp x c k b e)) := by
    intro b c e
    rw [C.covariantRiemannComp_pair_symm hdom hg e b c k,
      C.covariantRiemannComp_skew_last x c k e b]
    ring
  have hric : ∀ e, C.ricciComp x e k =
      ∑ b, ∑ c, C.ginvComp x b c * C.covariantRiemannComp x c k b e := by
    intro e
    rw [C.ricciComp_symm hdom hg e k, ricciComp_def]
    exact Finset.sum_congr rfl fun b _ =>
      C.riemannComp_eq_sum_ginvComp_covariantRiemannComp hx b k b e
  simp only [hric, C.riemannComp_eq_sum_ginvComp_covariantRiemannComp hx a, Finset.mul_sum, hterm,
    Finset.sum_neg_distrib]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]

/-- The Ricci components of a `C³` metric are differentiable. -/
lemma ricciComp_differentiableAt {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, ContDiffAt ℝ 3 (fun y => C.gComp y i j) x)
    (a b : Fin 1 ⊕ Fin d) : DifferentiableAt ℝ (fun y => C.ricciComp y a b) x :=
  DifferentiableAt.fun_sum fun r _ => C.riemannComp_differentiableAt hdom hg r a r b

/-- The Ricci scalar of a `C³` metric is differentiable. -/
lemma ricciScalar_differentiableAt {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, ContDiffAt ℝ 3 (fun y => C.gComp y i j) x) :
    DifferentiableAt ℝ C.ricciScalar x :=
  DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
    (C.ginvComp_differentiableAt hdom (fun i j => (hg i j).differentiableAt three_ne_zero)
      a b).fun_mul (C.ricciComp_differentiableAt hdom hg a b)

/-!

## D. The contracted Bianchi identity

-/

/-- The covariant divergence of a field of type `(0, 2)` on its first index:
`∇^a T_{ab} = g^{ae} ∇_e T_{ab}`. -/
noncomputable def covariantDivergence {d : ℕ} (C : CoordinateMetric d)
    (T : SpaceTime d → Fin 1 ⊕ Fin d → Fin 1 ⊕ Fin d → ℝ) (x : SpaceTime d)
    (b : Fin 1 ⊕ Fin d) : ℝ :=
  ∑ a, ∑ e, C.ginvComp x a e * C.covariantDerivZeroTwo T x e a b

/-- The second Bianchi identity contracted once:
`∇_a R^a_{bck} - ∇_c Ric_{bk} + ∇_k Ric_{bc} = 0`. -/
lemma second_bianchi_contract {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, ContDiffAt ℝ 3 (fun y => C.gComp y i j) x)
    (b c k : Fin 1 ⊕ Fin d) :
    (∑ a, C.covariantDerivOneThree C.riemannComp x a a b c k)
      - C.covariantDerivZeroTwo C.ricciComp x c b k
      + C.covariantDerivZeroTwo C.ricciComp x k b c = 0 := by
  have hR := C.riemannComp_differentiableAt hdom hg
  have hc : (∑ a, C.covariantDerivOneThree C.riemannComp x c a b a k) =
      C.covariantDerivZeroTwo C.ricciComp x c b k := C.sum_covariantDerivOneThree hR c b k
  have hk : (∑ a, C.covariantDerivOneThree C.riemannComp x k a b a c) =
      C.covariantDerivZeroTwo C.ricciComp x k b c := C.sum_covariantDerivOneThree hR k b c
  rw [← hc, ← hk, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h := C.second_bianchi hdom hg a b a c k
  rw [C.covariantDerivOneThree_riemannComp_skew_last x c a b k a] at h
  linarith

/-- The contraction of `∇_a R^a_{bck}` with `g^{bc}` is minus the divergence of the Ricci
tensor. -/
lemma sum_ginvComp_mul_covariantDerivOneThree_riemannComp {d : ℕ} (C : CoordinateMetric d)
    {x : SpaceTime d} (hdom : C.domain ∈ nhds x)
    (hg : ∀ i j, ContDiffAt ℝ 3 (fun y => C.gComp y i j) x) (k : Fin 1 ⊕ Fin d) :
    (∑ b, ∑ c, C.ginvComp x b c *
        ∑ a, C.covariantDerivOneThree C.riemannComp x a a b c k) =
      -C.covariantDivergence C.ricciComp x k := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  have hgD : ∀ i j, DifferentiableAt ℝ (fun y => C.gComp y i j) x :=
    fun i j => (hg i j).differentiableAt three_ne_zero
  have hcontr : ∀ᶠ y in nhds x,
      (fun i j => ∑ b, ∑ c, C.ginvComp y b c * C.riemannComp y i b c j) =
        fun i j => -∑ e, C.ginvComp y i e * C.ricciComp y e j := by
    have hg2 : ∀ᶠ y in nhds x, ∀ i j, ContDiffAt ℝ 2 (fun z => C.gComp z i j) y :=
      Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
        ((hg i j).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).eventually (by simp)
    filter_upwards [eventually_eventually_nhds.2 hdom, hg2] with y hy hgy
    exact funext fun i => funext fun j => C.sum_ginvComp_mul_riemannComp hy hgy i j
  have hterm : ∀ a, (∑ b, ∑ c, C.ginvComp x b c *
      C.covariantDerivOneThree C.riemannComp x a a b c k) =
        -∑ e, C.ginvComp x a e * C.covariantDerivZeroTwo C.ricciComp x a e k := by
    intro a
    rw [← C.covariantDerivOneOne_contract hdom hgD (C.riemannComp_differentiableAt hdom hg) a a k,
      C.covariantDerivOneOne_congr hcontr, C.covariantDerivOneOne_neg x
        (fun y i j => ∑ e, C.ginvComp y i e * C.ricciComp y e j),
      C.covariantDerivOneOne_raise hdom hgD (C.ricciComp_differentiableAt hdom hg)]
  calc (∑ b, ∑ c, C.ginvComp x b c * ∑ a, C.covariantDerivOneThree C.riemannComp x a a b c k)
      = ∑ a, ∑ b, ∑ c, C.ginvComp x b c *
          C.covariantDerivOneThree C.riemannComp x a a b c k := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = -C.covariantDivergence C.ricciComp x k := by
        simp only [hterm, Finset.sum_neg_distrib, covariantDivergence]
        rw [Finset.sum_comm]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => by
          rw [C.ginvComp_symm hx])

/-- The contracted Bianchi identity for a `C³` metric: `∇^a Ric_{ab} = (1/2) ∂_b R`. -/
theorem contracted_bianchi {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, ContDiffAt ℝ 3 (fun y => C.gComp y i j) x)
    (b : Fin 1 ⊕ Fin d) :
    C.covariantDivergence C.ricciComp x b = (1 / 2) * ∂_ b C.ricciScalar x := by
  have hscalar : ∂_ b C.ricciScalar x =
      ∑ i, ∑ j, C.ginvComp x i j * C.covariantDerivZeroTwo C.ricciComp x b i j :=
    C.deriv_contract_ginvComp hdom (fun i j => (hg i j).differentiableAt three_ne_zero)
      (C.ricciComp_differentiableAt hdom hg) b
  have hsum : (∑ i, ∑ j, C.ginvComp x i j *
      ((∑ a, C.covariantDerivOneThree C.riemannComp x a a i j b)
        - C.covariantDerivZeroTwo C.ricciComp x j i b
        + C.covariantDerivZeroTwo C.ricciComp x b i j)) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [C.second_bianchi_contract hdom hg i j b, mul_zero]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  rw [C.sum_ginvComp_mul_covariantDerivOneThree_riemannComp hdom hg b, ← hscalar] at hsum
  have hdiv : (∑ i, ∑ j, C.ginvComp x i j * C.covariantDerivZeroTwo C.ricciComp x j i b) =
      C.covariantDivergence C.ricciComp x b := rfl
  rw [hdiv] at hsum
  linarith

end CoordinateMetric

end GeneralRelativity
