/-
Copyright (c) 2026 Yusuf Ali-Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yusuf Ali-Khan
-/
module

public import CurvatureIdentities.ContractedBianchi
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Einstein

/-!

# The Einstein tensor is divergence free

The vanishing covariant divergence of the Einstein tensor of a coordinate metric

## i. Overview

Since the metric is parallel, `∇_e G_{ab} = ∇_e Ric_{ab} - (1/2) (∂_e R) g_{ab}`. The contracted
Bianchi identity `∇^a Ric_{ab} = (1/2) ∂_b R` then gives `∇^a G_{ab} = 0`. Through Einstein's
equations this is the local conservation of energy and momentum.

## ii. Key results

- `CoordinateMetric.covariantDerivZeroTwo_einsteinComp` : the covariant derivative of the Einstein
  tensor.
- `CoordinateMetric.covariantDivergence_einsteinComp` : `∇^a G_{ab} = 0`.

## iii. Table of contents

- A. The divergence of the Einstein tensor

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]

-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime

namespace CoordinateMetric

/-!

## A. The divergence of the Einstein tensor

-/

/-- The covariant derivative of the Einstein tensor:
`∇_e G_{ab} = ∇_e Ric_{ab} - (1/2) (∂_e R) g_{ab}`. -/
lemma covariantDerivZeroTwo_einsteinComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, ContDiffAt ℝ 3 (fun y => C.gComp y i j) x)
    (e a b : Fin 1 ⊕ Fin d) :
    C.covariantDerivZeroTwo C.einsteinComp x e a b =
      C.covariantDerivZeroTwo C.ricciComp x e a b
        - (1 / 2) * ∂_ e C.ricciScalar x * C.gComp x a b := by
  have hS := C.ricciScalar_differentiableAt hdom hg
  have hgD := (hg a b).differentiableAt three_ne_zero
  have hpar := C.covariantDerivZeroTwo_gComp (mem_of_mem_nhds hdom) e a b
  have hderiv : ∂_ e (fun y => C.einsteinComp y a b) x = ∂_ e (fun y => C.ricciComp y a b) x
      - (1 / 2) * (∂_ e C.ricciScalar x * C.gComp x a b
        + C.ricciScalar x * ∂_ e (fun y => C.gComp y a b) x) := by
    simp only [einsteinComp_def, mul_assoc]
    rw [SpaceTime.deriv_sub_at e (C.ricciComp_differentiableAt hdom hg a b)
        ((hS.fun_mul hgD).const_mul _),
      SpaceTime.deriv_const_mul_at e _ (hS.fun_mul hgD), SpaceTime.deriv_mul_at e hS hgD]
  have hpull : ∀ w v : Fin 1 ⊕ Fin d → ℝ, (∑ f, w f * (1 / 2 * C.ricciScalar x * v f)) =
      1 / 2 * C.ricciScalar x * ∑ f, w f * v f := fun w v => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  simp only [covariantDerivZeroTwo] at hpar ⊢
  rw [hderiv]
  simp only [einsteinComp_def, mul_sub, Finset.sum_sub_distrib, hpull]
  linear_combination -(1 / 2) * C.ricciScalar x * hpar

/-- The Einstein tensor of a `C³` metric is divergence free: `∇^a G_{ab} = 0`. -/
theorem covariantDivergence_einsteinComp {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x) (hg : ∀ i j, ContDiffAt ℝ 3 (fun y => C.gComp y i j) x)
    (b : Fin 1 ⊕ Fin d) : C.covariantDivergence C.einsteinComp x b = 0 := by
  have hx : x ∈ C.domain := mem_of_mem_nhds hdom
  have htrace : (∑ a, ∑ e, C.ginvComp x a e * (1 / 2 * ∂_ e C.ricciScalar x * C.gComp x a b)) =
      1 / 2 * ∂_ b C.ricciScalar x := by
    rw [Finset.sum_comm]
    have hterm : ∀ e, (∑ a, C.ginvComp x a e * (1 / 2 * ∂_ e C.ricciScalar x * C.gComp x a b)) =
        1 / 2 * ∂_ e C.ricciScalar x * if e = b then 1 else 0 := by
      intro e
      rw [← C.sum_ginv_mul_g hx e b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [C.ginvComp_symm hx a e]; ring
    simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hdiv : C.covariantDivergence C.einsteinComp x b = C.covariantDivergence C.ricciComp x b
      - ∑ a, ∑ e, C.ginvComp x a e * (1 / 2 * ∂_ e C.ricciScalar x * C.gComp x a b) := by
    simp only [covariantDivergence, C.covariantDerivZeroTwo_einsteinComp hdom hg, mul_sub,
      Finset.sum_sub_distrib]
  rw [hdiv, htrace, C.contracted_bianchi hdom hg b, sub_self]

end CoordinateMetric

end GeneralRelativity
