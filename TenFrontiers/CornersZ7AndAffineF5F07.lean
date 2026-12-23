/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

TenFrontiers — Module 7c (`F07` / `M17` / `M19` / `S1`):
EXACT 2D CORNERS `c₂(ℤ/7ℤ) = 22`, EXACT `r₃(𝔽₅²) = 6`, AND EXACT JAMISON–BROUWER–SCHRIJVER `r₅(𝔽₅²) = 16`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

import TenFrontiers.PaleyCoreF07

namespace TenFrontiers.ExactExtremalsF07

/-! ### Part 1: Pure-Kernel Exact 2D Corners `c₂(ℤ/7ℤ) = 22` (`F07` / `S1` / `M19`) -/

def IsCornerFreeZ7 (A : Nat → Bool) : Prop :=
  ∀ x y d : Nat, x < 7 → y < 7 → 1 ≤ d → d < 7 →
    ¬ (A (7 * x + y) = true ∧ A (7 * ((x + d) % 7) + y) = true ∧ A (7 * x + (y + d) % 7) = true)

def witC2Z7List : List Nat :=
  [0, 1, 2, 10, 11, 12, 15, 16, 19, 21, 23, 26, 30, 31, 32, 34, 36, 39, 41, 42, 45, 48]

def witC2Z7 (v : Nat) : Bool := witC2Z7List.contains v

def checkCornerFreeZ7 (A : Nat → Bool) : Bool :=
  (List.range 7).all (fun x =>
    (List.range 7).all (fun y =>
      (List.range 6).all (fun k =>
        let d := k + 1
        !(A (7 * x + y) && A (7 * ((x + d) % 7) + y) && A (7 * x + (y + d) % 7)))))

theorem isCornerFreeZ7_of_check {A : Nat → Bool} (h : checkCornerFreeZ7 A = true) :
    IsCornerFreeZ7 A := by
  intro x y d hx hy hd1 hd7 ⟨h1, h2, h3⟩
  unfold checkCornerFreeZ7 at h
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  have hcur := h x hx y hy (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega, h1, h2, h3] at hcur
  simp at hcur

def bit7 (m y : Nat) : Bool := (m / (2 ^ y)) % 2 == 1

def pop7 (m : Nat) : Nat :=
  (if bit7 m 0 then 1 else 0) + (if bit7 m 1 then 1 else 0) +
  (if bit7 m 2 then 1 else 0) + (if bit7 m 3 then 1 else 0) +
  (if bit7 m 4 then 1 else 0) + (if bit7 m 5 then 1 else 0) +
  (if bit7 m 6 then 1 else 0)

def rowMaskZ7 (A : Nat → Bool) (r : Nat) : Nat :=
  (if A (7 * r + 0) then 1 else 0) + (if A (7 * r + 1) then 2 else 0) +
  (if A (7 * r + 2) then 4 else 0) + (if A (7 * r + 3) then 8 else 0) +
  (if A (7 * r + 4) then 16 else 0) + (if A (7 * r + 5) then 32 else 0) +
  (if A (7 * r + 6) then 64 else 0)

theorem rowMaskZ7_lt (A : Nat → Bool) (r : Nat) : rowMaskZ7 A r < 128 := by
  unfold rowMaskZ7
  cases A (7 * r + 0) <;> cases A (7 * r + 1) <;> cases A (7 * r + 2) <;>
  cases A (7 * r + 3) <;> cases A (7 * r + 4) <;> cases A (7 * r + 5) <;>
  cases A (7 * r + 6) <;> decide

theorem bit7_rowMaskZ7 (A : Nat → Bool) (r y : Nat) (hy : y < 7) :
    bit7 (rowMaskZ7 A r) y = A (7 * r + y) := by
  have hyc : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 := by omega
  unfold rowMaskZ7 bit7
  rcases hyc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases A (7 * r + 0) <;> cases A (7 * r + 1) <;> cases A (7 * r + 2) <;>
    cases A (7 * r + 3) <;> cases A (7 * r + 4) <;> cases A (7 * r + 5) <;>
    cases A (7 * r + 6) <;> decide

theorem countN_add7 (A : Nat → Bool) (r : Nat) :
    countN A (7 * r + 7) = countN A (7 * r) + pop7 (rowMaskZ7 A r) := by
  unfold pop7
  rw [bit7_rowMaskZ7 A r 0 (by decide), bit7_rowMaskZ7 A r 1 (by decide),
      bit7_rowMaskZ7 A r 2 (by decide), bit7_rowMaskZ7 A r 3 (by decide),
      bit7_rowMaskZ7 A r 4 (by decide), bit7_rowMaskZ7 A r 5 (by decide),
      bit7_rowMaskZ7 A r 6 (by decide)]
  simp only [countN, Nat.add_zero]
  omega

theorem pop7_rowMaskZ7_sum (A : Nat → Bool) :
    countN A 49 =
      pop7 (rowMaskZ7 A 0) + pop7 (rowMaskZ7 A 1) + pop7 (rowMaskZ7 A 2) +
      pop7 (rowMaskZ7 A 3) + pop7 (rowMaskZ7 A 4) + pop7 (rowMaskZ7 A 5) +
      pop7 (rowMaskZ7 A 6) := by
  have h6 : countN A 49 = countN A 42 + pop7 (rowMaskZ7 A 6) := countN_add7 A 6
  have h5 : countN A 42 = countN A 35 + pop7 (rowMaskZ7 A 5) := countN_add7 A 5
  have h4 : countN A 35 = countN A 28 + pop7 (rowMaskZ7 A 4) := countN_add7 A 4
  have h3 : countN A 28 = countN A 21 + pop7 (rowMaskZ7 A 3) := countN_add7 A 3
  have h2 : countN A 21 = countN A 14 + pop7 (rowMaskZ7 A 2) := countN_add7 A 2
  have h1 : countN A 14 = countN A 7 + pop7 (rowMaskZ7 A 1) := countN_add7 A 1
  have h0 : countN A 7 = countN A 0 + pop7 (rowMaskZ7 A 0) := countN_add7 A 0
  have hz : countN A 0 = 0 := rfl
  omega

theorem pop7_le_7_all : ∀ m < 128, pop7 m ≤ 7 := by
  have hall : (List.range 128).all (fun m => pop7 m ≤ 7) = true := by decide +kernel
  intro m hm; exact of_decide_eq_true (List.all_eq_true.mp hall m (List.mem_range.mpr hm))

theorem pop7_eq_7_imp_bit7 : ∀ m < 128, pop7 m = 7 → ∀ y < 7, bit7 m y = true := by
  have hall : (List.range 128).all (fun m =>
      if pop7 m == 7 then (List.range 7).all (fun y => bit7 m y) else true) = true := by decide +kernel
  intro m hm h7 y hy
  have hc := List.all_eq_true.mp hall m (List.mem_range.mpr hm)
  simp only [h7, beq_self_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at hc
  exact hc y hy

def inv7 (a : Nat) : Nat :=
  if a % 7 == 1 then 1 else if a % 7 == 2 then 4 else if a % 7 == 3 then 5
  else if a % 7 == 4 then 2 else if a % 7 == 5 then 3 else 6

def affineZ7 (A : Nat → Bool) (a rx by_ v : Nat) : Bool :=
  A (7 * ((inv7 a * (v / 7) + rx) % 7) + (inv7 a * (v % 7 + 7 - by_ % 7)) % 7)

theorem affineZ7_preserves (A : Nat → Bool) (hcf : IsCornerFreeZ7 A)
    (a rx by_ : Nat) (ha1 : 1 ≤ a) (ha7 : a < 7) (hrx : rx < 7) (hby : by_ < 7) :
    IsCornerFreeZ7 (affineZ7 A a rx by_) ∧ countN (affineZ7 A a rx by_) 49 = countN A 49 := by
  let ia := inv7 a
  have hinv_ok : (a * ia) % 7 = 1 ∧ (ia * a) % 7 = 1 ∧ 1 ≤ ia ∧ ia < 7 := by
    dsimp only [ia, inv7]
    have hac : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
    rcases hac with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  constructor
  · intro x y d hx hy hd1 hd7 ⟨h1, h2, h3⟩
    unfold affineZ7 at h1 h2 h3
    have hxd := Nat.mod_lt (x + d) (by decide : 0 < 7)
    have hyd := Nat.mod_lt (y + d) (by decide : 0 < 7)
    have e1 : (7 * x + y) / 7 = x ∧ (7 * x + y) % 7 = y := by omega
    have e2 : (7 * ((x + d) % 7) + y) / 7 = (x + d) % 7 ∧ (7 * ((x + d) % 7) + y) % 7 = y := by omega
    have e3 : (7 * x + (y + d) % 7) / 7 = x ∧ (7 * x + (y + d) % 7) % 7 = (y + d) % 7 := by omega
    rw [e1.1, e1.2] at h1; rw [e2.1, e2.2] at h2; rw [e3.1, e3.2] at h3
    let X := (ia * x + rx) % 7
    let Y := (ia * (y + 7 - by_ % 7)) % 7
    let D := (ia * d) % 7
    have hD1 : 1 ≤ D := by
      have hall : (List.range 6).all (fun u => (List.range 6).all (fun v => 1 ≤ ((u + 1) * (v + 1)) % 7)) = true := by
        decide +kernel
      have hc := List.all_eq_true.mp (List.all_eq_true.mp hall (ia - 1) (List.mem_range.mpr (by omega)))
        (d - 1) (List.mem_range.mpr (by omega))
      rw [show ia - 1 + 1 = ia by omega, show d - 1 + 1 = d by omega] at hc
      exact of_decide_eq_true hc
    have hX : (ia * ((x + d) % 7) + rx) % 7 = (X + D) % 7 := by
      dsimp only [X, D]
      have hmul : (ia * ((x + d) % 7)) % 7 = (ia * (x + d)) % 7 := by
        rw [Nat.mul_mod ia ((x + d) % 7), Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.add_mod (ia * ((x + d) % 7)), hmul, ← Nat.add_mod,
          Nat.add_mod ((ia * x + rx) % 7), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; rw [Nat.mul_add]; omega
    have hY : (ia * ((y + d) % 7 + 7 - by_ % 7)) % 7 = (Y + D) % 7 := by
      dsimp only [Y, D]
      have hby_eq : by_ % 7 = by_ := Nat.mod_eq_of_lt hby
      rw [hby_eq]
      have hlin : ((y + d) % 7 + 7 - by_) % 7 = (y + 7 - by_ + d) % 7 := by
        have h1' : (y + d) % 7 + (7 - by_) = ((y + d) % 7 + 7 - by_) := by omega
        have h2' : (y + 7 - by_) + d = (y + d) + (7 - by_) := by omega
        rw [← h1', Nat.add_mod ((y + d) % 7), Nat.mod_mod, ← Nat.add_mod, h2']
      have hmulL : (ia * ((y + d) % 7 + 7 - by_)) % 7 = (ia * (y + 7 - by_ + d)) % 7 := by
        rw [Nat.mul_mod, hlin, ← Nat.mul_mod]
      rw [hmulL, Nat.mul_add, Nat.add_mod]
    have h2' : A (7 * ((X + D) % 7) + Y) = true := by rw [← hX]; exact h2
    have h3' : A (7 * X + (Y + D) % 7) = true := by rw [← hY]; exact h3
    exact hcf X Y D (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hD1 (Nat.mod_lt _ (by decide)) ⟨h1, h2', h3'⟩
  · let phi : Nat → Nat := fun v => 7 * ((ia * (v / 7) + rx) % 7) + (ia * (v % 7 + 7 - by_ % 7)) % 7
    let psi : Nat → Nat := fun u => 7 * ((a * (u / 7 + 7 - rx)) % 7) + (a * (u % 7) + by_) % 7
    have hmod_inv : ∀ x : Nat, x < 7 → (a * (ia * x)) % 7 = x ∧ (ia * (a * x)) % 7 = x := by
      intro x hx
      constructor
      · rw [← Nat.mul_assoc, Nat.mul_mod (a * ia), hinv_ok.1, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
      · rw [← Nat.mul_assoc, Nat.mul_mod (ia * a), hinv_ok.2.1, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]
    refine countN_bijection_eq A (affineZ7 A a rx by_) phi psi ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro v _; dsimp only [phi]
      have := Nat.mod_lt (ia * (v / 7) + rx) (by decide : 0 < 7)
      have := Nat.mod_lt (ia * (v % 7 + 7 - by_ % 7)) (by decide : 0 < 7); omega
    · intro u _; dsimp only [psi]
      have := Nat.mod_lt (a * (u / 7 + 7 - rx)) (by decide : 0 < 7)
      have := Nat.mod_lt (a * (u % 7) + by_) (by decide : 0 < 7); omega
    · intro v hv
      have h1 := Nat.mod_lt (ia * (v / 7) + rx) (by decide : 0 < 7)
      have h2 := Nat.mod_lt (ia * (v % 7 + 7 - by_ % 7)) (by decide : 0 < 7)
      dsimp only [phi, psi]
      have hd : (7 * ((ia * (v / 7) + rx) % 7) + (ia * (v % 7 + 7 - by_ % 7)) % 7) / 7 = (ia * (v / 7) + rx) % 7 := by omega
      have hm : (7 * ((ia * (v / 7) + rx) % 7) + (ia * (v % 7 + 7 - by_ % 7)) % 7) % 7 = (ia * (v % 7 + 7 - by_ % 7)) % 7 := by omega
      rw [hd, hm]
      have hx_eq : (a * ((ia * (v / 7) + rx) % 7 + 7 - rx)) % 7 = v / 7 := by
        have hstep : ((ia * (v / 7) + rx) % 7 + 7 - rx) % 7 = (ia * (v / 7)) % 7 := by
          have hsub : (ia * (v / 7) + rx) % 7 + (7 - rx) = (ia * (v / 7) + rx) % 7 + 7 - rx := by omega
          rw [← hsub, Nat.add_mod ((ia * (v / 7) + rx) % 7), Nat.mod_mod, ← Nat.add_mod,
              show ia * (v / 7) + rx + (7 - rx) = ia * (v / 7) + 7 by omega, Nat.add_mod_right]
        rw [Nat.mul_mod, hstep, ← Nat.mul_mod, (hmod_inv (v / 7) (by omega)).1]
      have hy_eq : (a * ((ia * (v % 7 + 7 - by_ % 7)) % 7) + by_) % 7 = v % 7 := by
        have hby_eq : by_ % 7 = by_ := Nat.mod_eq_of_lt hby
        rw [hby_eq]
        have hmul : (a * ((ia * (v % 7 + 7 - by_)) % 7)) % 7 = (v % 7 + 7 - by_) % 7 := by
          rw [Nat.mul_mod a ((ia * _) % 7), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
              Nat.mul_mod (a * ia), hinv_ok.1, Nat.one_mul, Nat.mod_mod]
        rw [Nat.add_mod (a * _), hmul, ← Nat.add_mod,
            show v % 7 + 7 - by_ + by_ = v % 7 + 7 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
      rw [hx_eq, hy_eq]; omega
    · intro u hu
      have h1 := Nat.mod_lt (a * (u / 7 + 7 - rx)) (by decide : 0 < 7)
      have h2 := Nat.mod_lt (a * (u % 7) + by_) (by decide : 0 < 7)
      dsimp only [phi, psi]
      have hd : (7 * ((a * (u / 7 + 7 - rx)) % 7) + (a * (u % 7) + by_) % 7) / 7 = (a * (u / 7 + 7 - rx)) % 7 := by omega
      have hm : (7 * ((a * (u / 7 + 7 - rx)) % 7) + (a * (u % 7) + by_) % 7) % 7 = (a * (u % 7) + by_) % 7 := by omega
      rw [hd, hm]
      have hx_eq : (ia * ((a * (u / 7 + 7 - rx)) % 7) + rx) % 7 = u / 7 := by
        have hmul : (ia * ((a * (u / 7 + 7 - rx)) % 7)) % 7 = (u / 7 + 7 - rx) % 7 := by
          rw [Nat.mul_mod ia ((a * _) % 7), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
              Nat.mul_mod (ia * a), hinv_ok.2.1, Nat.one_mul, Nat.mod_mod]
        rw [Nat.add_mod (ia * _), hmul, ← Nat.add_mod,
            show u / 7 + 7 - rx + rx = u / 7 + 7 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      have hy_eq : (ia * ((a * (u % 7) + by_) % 7 + 7 - by_ % 7)) % 7 = u % 7 := by
        have hby_eq : by_ % 7 = by_ := Nat.mod_eq_of_lt hby
        rw [hby_eq]
        have hstep : ((a * (u % 7) + by_) % 7 + 7 - by_) % 7 = (a * (u % 7)) % 7 := by
          have hsub : (a * (u % 7) + by_) % 7 + (7 - by_) = (a * (u % 7) + by_) % 7 + 7 - by_ := by omega
          rw [← hsub, Nat.add_mod ((a * (u % 7) + by_) % 7), Nat.mod_mod, ← Nat.add_mod,
              show a * (u % 7) + by_ + (7 - by_) = a * (u % 7) + 7 by omega, Nat.add_mod_right]
        rw [Nat.mul_mod, hstep, ← Nat.mul_mod, (hmod_inv (u % 7) (Nat.mod_lt _ (by decide))).2]
      rw [hx_eq, hy_eq]; omega

def affineMask7 (a by_ m : Nat) : Nat :=
  (if bit7 m ((inv7 a * (0 + 7 - by_)) % 7) then 1 else 0) +
  (if bit7 m ((inv7 a * (1 + 7 - by_)) % 7) then 2 else 0) +
  (if bit7 m ((inv7 a * (2 + 7 - by_)) % 7) then 4 else 0) +
  (if bit7 m ((inv7 a * (3 + 7 - by_)) % 7) then 8 else 0) +
  (if bit7 m ((inv7 a * (4 + 7 - by_)) % 7) then 16 else 0) +
  (if bit7 m ((inv7 a * (5 + 7 - by_)) % 7) then 32 else 0) +
  (if bit7 m ((inv7 a * (6 + 7 - by_)) % 7) then 64 else 0)

theorem rowMaskZ7_affine_zero (A : Nat → Bool) (a rx by_ : Nat) (hrx : rx < 7) (hby : by_ < 7) :
    rowMaskZ7 (affineZ7 A a rx by_) 0 = affineMask7 a by_ (rowMaskZ7 A rx) := by
  have h0 := bit7_rowMaskZ7 A rx ((inv7 a * (0 + 7 - by_)) % 7) (Nat.mod_lt _ (by decide))
  have h1 := bit7_rowMaskZ7 A rx ((inv7 a * (1 + 7 - by_)) % 7) (Nat.mod_lt _ (by decide))
  have h2 := bit7_rowMaskZ7 A rx ((inv7 a * (2 + 7 - by_)) % 7) (Nat.mod_lt _ (by decide))
  have h3 := bit7_rowMaskZ7 A rx ((inv7 a * (3 + 7 - by_)) % 7) (Nat.mod_lt _ (by decide))
  have h4 := bit7_rowMaskZ7 A rx ((inv7 a * (4 + 7 - by_)) % 7) (Nat.mod_lt _ (by decide))
  have h5 := bit7_rowMaskZ7 A rx ((inv7 a * (5 + 7 - by_)) % 7) (Nat.mod_lt _ (by decide))
  have h6 := bit7_rowMaskZ7 A rx ((inv7 a * (6 + 7 - by_)) % 7) (Nat.mod_lt _ (by decide))
  unfold affineMask7
  rw [h0, h1, h2, h3, h4, h5, h6]
  unfold rowMaskZ7 affineZ7
  have hby_eq : by_ % 7 = by_ := Nat.mod_eq_of_lt hby
  have hrx_eq : rx % 7 = rx := Nat.mod_eq_of_lt hrx
  simp [hby_eq, hrx_eq]

def checkAllMasksOrbit : Bool :=
  (List.range 128).all (fun m =>
    if 4 ≤ pop7 m && pop7 m ≤ 6 then
      (List.range 6).any (fun k =>
        (List.range 7).any (fun b =>
          let m' := affineMask7 (k + 1) b m
          m' == 15 || m' == 23 || m' == 31 || m' == 63))
    else true)

theorem mask_orbit_canon {m : Nat} (hm : m < 128) (hlo : 4 ≤ pop7 m) (hhi : pop7 m ≤ 6) :
    ∃ a b : Nat, 1 ≤ a ∧ a < 7 ∧ b < 7 ∧
      (affineMask7 a b m = 15 ∨ affineMask7 a b m = 23 ∨ affineMask7 a b m = 31 ∨ affineMask7 a b m = 63) := by
  have hall : checkAllMasksOrbit = true := by decide +kernel
  unfold checkAllMasksOrbit at hall
  have hcur := List.all_eq_true.mp hall m (List.mem_range.mpr hm)
  have hcond : (4 ≤ pop7 m && pop7 m ≤ 6) = true := by simp [hlo, hhi]
  rw [hcond] at hcur
  simp only [↓reduceIte, List.any_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hcur
  rcases hcur with ⟨k, hk, b, hb, hm'⟩
  refine ⟨k + 1, b, by omega, by omega, hb, ?_⟩
  rcases hm' with ((h1 | h2) | h3) | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

theorem pop7_affine_row_eq (A : Nat → Bool) (a rx by_ r : Nat) (hby : by_ < 7)
    (ha1 : 1 ≤ a) (ha7 : a < 7) :
    pop7 (rowMaskZ7 (affineZ7 A a rx by_) r) = pop7 (rowMaskZ7 A ((inv7 a * r + rx) % 7)) := by
  let ia := inv7 a
  have hinv_ok : (a * ia) % 7 = 1 ∧ (ia * a) % 7 = 1 ∧ 1 ≤ ia ∧ ia < 7 := by
    dsimp only [ia, inv7]
    have hac : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
    rcases hac with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let R := (ia * r + rx) % 7
  have hpop_eq : ∀ f : Nat → Bool,
      pop7 (rowMaskZ7 f r) = countN (fun y => f (7 * r + y)) 7 := by
    intro f; unfold pop7
    rw [bit7_rowMaskZ7 f r 0 (by decide), bit7_rowMaskZ7 f r 1 (by decide),
        bit7_rowMaskZ7 f r 2 (by decide), bit7_rowMaskZ7 f r 3 (by decide),
        bit7_rowMaskZ7 f r 4 (by decide), bit7_rowMaskZ7 f r 5 (by decide),
        bit7_rowMaskZ7 f r 6 (by decide)]
    simp only [countN]; omega
  have hpop_eqR : pop7 (rowMaskZ7 A R) = countN (fun y => A (7 * R + y)) 7 := by
    unfold pop7
    rw [bit7_rowMaskZ7 A R 0 (by decide), bit7_rowMaskZ7 A R 1 (by decide),
        bit7_rowMaskZ7 A R 2 (by decide), bit7_rowMaskZ7 A R 3 (by decide),
        bit7_rowMaskZ7 A R 4 (by decide), bit7_rowMaskZ7 A R 5 (by decide),
        bit7_rowMaskZ7 A R 6 (by decide)]
    simp only [countN]; omega
  rw [hpop_eq, hpop_eqR]
  let phi : Nat → Nat := fun y => (ia * (y + 7 - by_ % 7)) % 7
  let psi : Nat → Nat := fun u => (a * u + by_) % 7
  have hby_eq : by_ % 7 = by_ := Nat.mod_eq_of_lt hby
  refine countN_bijection_eq (fun y => A (7 * R + y)) (fun y => affineZ7 A a rx by_ (7 * r + y)) phi psi
    (fun _ _ => Nat.mod_lt _ (by decide)) (fun _ _ => Nat.mod_lt _ (by decide)) ?_ ?_ ?_
  · intro y hy
    dsimp only [phi, psi]; rw [hby_eq]
    have hmul : (a * ((ia * (y + 7 - by_)) % 7)) % 7 = (y + 7 - by_) % 7 := by
      rw [Nat.mul_mod a ((ia * _) % 7), Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
          Nat.mul_mod (a * ia), hinv_ok.1, Nat.one_mul, Nat.mod_mod]
    rw [Nat.add_mod (a * _), hmul, ← Nat.add_mod, show y + 7 - by_ + by_ = y + 7 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  · intro u hu
    dsimp only [phi, psi]; rw [hby_eq]
    have hstep : ((a * u + by_) % 7 + 7 - by_) % 7 = (a * u) % 7 := by
      have hsub : (a * u + by_) % 7 + (7 - by_) = (a * u + by_) % 7 + 7 - by_ := by omega
      rw [← hsub, Nat.add_mod ((a * u + by_) % 7), Nat.mod_mod, ← Nat.add_mod,
          show a * u + by_ + (7 - by_) = a * u + 7 by omega, Nat.add_mod_right]
    rw [Nat.mul_mod, hstep, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod (ia * a),
        hinv_ok.2.1, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hu]
  · intro y hy
    unfold affineZ7; dsimp only [phi, R]
    have hdiv : (7 * r + y) / 7 = r := by omega
    have hmod : (7 * r + y) % 7 = y := by omega
    rw [hdiv, hmod]

def compatZ7 (d m1 m2 : Nat) : Bool :=
  (List.range 7).all (fun y => !(bit7 m1 y && bit7 m2 y && bit7 m1 ((y + d) % 7)))

theorem compatZ7_of_cornerFree {A : Nat → Bool} (hcf : IsCornerFreeZ7 A)
    {r1 r2 : Nat} (hr1 : r1 < 7) (hr2 : r2 < 7) (hne : r1 ≠ r2) :
    compatZ7 ((r2 + 7 - r1) % 7) (rowMaskZ7 A r1) (rowMaskZ7 A r2) = true := by
  unfold compatZ7
  rw [List.all_eq_true]
  intro y hy
  have hylt := List.mem_range.mp hy
  rw [bit7_rowMaskZ7 A r1 y hylt, bit7_rowMaskZ7 A r2 y hylt,
      bit7_rowMaskZ7 A r1 ((y + (r2 + 7 - r1) % 7) % 7) (Nat.mod_lt _ (by decide))]
  have hd_pos : 1 ≤ (r2 + 7 - r1) % 7 := by
    by_cases hlt : r1 < r2
    · rw [show r2 + 7 - r1 = (r2 - r1) + 7 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hr2_eq : (r1 + (r2 + 7 - r1) % 7) % 7 = r2 := by
    rw [Nat.add_mod r1, Nat.mod_mod, ← Nat.add_mod,
        show r1 + (r2 + 7 - r1) = r2 + 7 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr2]
  have hnot := hcf r1 y ((r2 + 7 - r1) % 7) hr1 hylt hd_pos (Nat.mod_lt _ (by decide))
  rw [hr2_eq] at hnot
  cases h1 : A (7 * r1 + y) <;> cases h2 : A (7 * r2 + y) <;>
    cases h3 : A (7 * r1 + (y + (r2 + 7 - r1) % 7) % 7) <;> simp
  exact hnot ⟨h1, h2, h3⟩

def maxPop7 : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.max (pop7 m) (maxPop7 ms)

theorem pop7_le_maxPop7 {m : Nat} {L : List Nat} (hm : m ∈ L) : pop7 m ≤ maxPop7 L := by
  induction L with
  | nil => cases hm
  | cons x xs ih =>
    unfold maxPop7
    rcases List.mem_cons.mp hm with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

def filterCandsZ7 (r m : Nat) : Nat → List (List Nat) → List (List Nat)
  | _, [] => []
  | rj, cj :: rest =>
      let d1 := (rj + 7 - r) % 7
      let d2 := (r + 7 - rj) % 7
      (cj.filter (fun mj => compatZ7 d1 m mj && compatZ7 d2 mj m)) ::
        filterCandsZ7 r m (rj + 1) rest

theorem filterCandsZ7_length (r m : Nat) :
    ∀ (r0 : Nat) (L : List (List Nat)), (filterCandsZ7 r m r0 L).length = L.length := by
  intro r0 L
  induction L generalizing r0 with
  | nil => rfl
  | cons _ _ ih => simp [filterCandsZ7, ih]

theorem filterCandsZ7_getElem (r m : Nat) :
    ∀ (L : List (List Nat)) (r0 i : Nat) (hi : i < L.length),
      (filterCandsZ7 r m r0 L)[i]'(by rw [filterCandsZ7_length]; exact hi) =
      L[i].filter (fun mj =>
        compatZ7 (((r0 + i) + 7 - r) % 7) m mj &&
        compatZ7 ((r + 7 - (r0 + i)) % 7) mj m) := by
  intro L
  induction L with
  | nil => intro _ _ hi; cases hi
  | cons x xs ih =>
    intro r0 i hi
    cases i with
    | zero => simp [filterCandsZ7]
    | succ i' =>
      simp only [filterCandsZ7, List.getElem_cons_succ]
      have := ih (r0 + 1) i' (by simp at hi; omega)
      simpa [show r0 + 1 + i' = r0 + (i' + 1) by omega] using this

def sumMaxPop7 : List (List Nat) → Nat
  | [] => 0
  | c :: cs => maxPop7 c + sumMaxPop7 cs

def sumRowPops (A : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | r, k + 1 => pop7 (rowMaskZ7 A r) + sumRowPops A (r + 1) k

/-- Fuel-indexed fixed-order row-by-row B&B (`1,300` total nodes across `{15, 23, 31, 63}`!). -/
def hasSum23Z7 : Nat → Nat → Nat → List (List Nat) → Bool
  | _, _, cur, [] => cur ≥ 23
  | 0, _, _, _ :: _ => false
  | fuel + 1, r, cur, c :: rest =>
      if cur + maxPop7 c + sumMaxPop7 rest < 23 then false
      else
        c.any (fun m =>
          let next := filterCandsZ7 r m (r + 1) rest
          next.all (fun lst => !lst.isEmpty) && hasSum23Z7 fuel (r + 1) (cur + pop7 m) next)

theorem sumRowPops_le_sumMaxPop7 {A : Nat → Bool} :
    ∀ (L : List (List Nat)) (r0 : Nat),
      (∀ (i : Nat) (hi : i < L.length), rowMaskZ7 A (r0 + i) ∈ L[i]) →
      sumRowPops A r0 L.length ≤ sumMaxPop7 L := by
  intro L
  induction L with
  | nil => intro _ _; simp [sumRowPops, sumMaxPop7]
  | cons c cs ih =>
    intro r0 hmem
    simp only [List.length_cons, sumRowPops, sumMaxPop7]
    have h0 := pop7_le_maxPop7 (hmem 0 (by simp))
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    have hrest := ih (r0 + 1) (fun i hi => by
      have := hmem (i + 1) (by simp; omega)
      simpa [show r0 + (i + 1) = r0 + 1 + i by omega] using this)
    omega

theorem hasSum23Z7_sound {A : Nat → Bool} (hcf : IsCornerFreeZ7 A) :
    ∀ (fuel : Nat) (rest : List (List Nat)) (r cur : Nat),
      rest.length ≤ fuel →
      r + rest.length = 7 →
      (∀ (i : Nat) (hi : i < rest.length), rowMaskZ7 A (r + i) ∈ rest[i]) →
      23 ≤ cur + sumRowPops A r rest.length →
      hasSum23Z7 fuel r cur rest = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro rest r cur hflen _ _ hsum
    cases rest with
    | nil =>
      simp only [hasSum23Z7, List.length_nil, sumRowPops, Nat.add_zero, decide_eq_true_eq] at hsum ⊢
      exact hsum
    | cons _ _ => simp at hflen
  | succ fuel ih =>
    intro rest r cur hflen hlen hmem hsum
    cases rest with
    | nil =>
      simp only [hasSum23Z7, List.length_nil, sumRowPops, Nat.add_zero, decide_eq_true_eq] at hsum ⊢
      exact hsum
    | cons c cs =>
      simp only [List.length_cons, sumRowPops] at hflen hlen hsum
      have hm0 : rowMaskZ7 A r ∈ c := by have := hmem 0 (by simp); simpa using this
      have hpop0 := pop7_le_maxPop7 hm0
      have hpopRest := sumRowPops_le_sumMaxPop7 (A := A) cs (r + 1) (fun i hi => by
        have := hmem (i + 1) (by simp; omega)
        simpa [show r + (i + 1) = r + 1 + i by omega] using this)
      have hnotlt : ¬ (cur + maxPop7 c + sumMaxPop7 cs < 23) := by omega
      unfold hasSum23Z7
      simp only [hnotlt, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      have hmem_next : ∀ (i : Nat) (hi : i < (filterCandsZ7 r (rowMaskZ7 A r) (r + 1) cs).length),
          rowMaskZ7 A ((r + 1) + i) ∈ (filterCandsZ7 r (rowMaskZ7 A r) (r + 1) cs)[i] := by
        intro i hi
        have hi' : i < cs.length := by rwa [filterCandsZ7_length] at hi
        rw [filterCandsZ7_getElem r (rowMaskZ7 A r) cs (r + 1) i hi', List.mem_filter, Bool.and_eq_true]
        have hprev := hmem (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ, show r + (i + 1) = r + 1 + i by omega] at hprev
        refine ⟨hprev, compatZ7_of_cornerFree hcf (by omega) (by omega) (by omega),
                       compatZ7_of_cornerFree hcf (by omega) (by omega) (by omega)⟩
      refine ⟨rowMaskZ7 A r, hm0, ?_, ?_⟩
      · intro lst hlst
        rcases List.getElem_of_mem hlst with ⟨i, hi, rfl⟩
        have hm := hmem_next i hi
        cases hne : (filterCandsZ7 r (rowMaskZ7 A r) (r + 1) cs)[i] with
        | nil => rw [hne] at hm; cases hm
        | cons _ _ => rfl
      · refine ih (filterCandsZ7 r (rowMaskZ7 A r) (r + 1) cs) (r + 1) (cur + pop7 (rowMaskZ7 A r))
          (by rw [filterCandsZ7_length]; omega) (by rw [filterCandsZ7_length]; omega) hmem_next ?_
        rw [filterCandsZ7_length]; omega

def initCandsZ7 (m0 : Nat) : List (List Nat) :=
  let M0 := pop7 m0
  [1, 2, 3, 4, 5, 6].map (fun r =>
    (List.range 128).filter (fun m =>
      pop7 m ≤ M0 && compatZ7 r m0 m && compatZ7 (7 - r) m m0))

def checkCanonC2Z7 : Bool :=
  [15, 23, 31, 63].all (fun m0 => !hasSum23Z7 6 1 (pop7 m0) (initCandsZ7 m0))

/-- **CROWN THEOREM (`F07` / `S1` / `M19`): EXACT 2D CORNERS `c₂(ℤ/7ℤ) = 22`!** -/
theorem exact_c2_z7_eq_22 :
    (IsCornerFreeZ7 witC2Z7 ∧ countN witC2Z7 49 = 22) ∧
    (∀ A : Nat → Bool, IsCornerFreeZ7 A → countN A 49 ≤ 22) := by
  refine ⟨⟨isCornerFreeZ7_of_check (by decide +kernel), by decide +kernel⟩, ?_⟩
  intro A hcf
  by_cases hle : countN A 49 ≤ 22
  · exact hle
  · exfalso
    have hge23 : 23 ≤ countN A 49 := by omega
    have hsum := pop7_rowMaskZ7_sum A
    have hmax_ex : ∃ rx < 7, ∀ r < 7, pop7 (rowMaskZ7 A r) ≤ pop7 (rowMaskZ7 A rx) := by
      have hex_max : ∀ (f : Nat → Nat) (n : Nat), 0 < n → ∃ rx < n, ∀ r < n, f r ≤ f rx := by
        intro f n
        induction n with
        | zero => intro h; omega
        | succ k ih =>
          intro _
          cases k with
          | zero => exact ⟨0, by decide, fun r hr => by have hr0 : r = 0 := (by omega); subst hr0; exact Nat.le_refl _⟩
          | succ k' =>
            obtain ⟨rx, hrx, hle'⟩ := ih (by omega)
            by_cases hcmp : f rx ≤ f (k' + 1)
            · refine ⟨k' + 1, by omega, fun r hr => ?_⟩
              by_cases hrk : r = k' + 1
              · subst hrk; exact Nat.le_refl _
              · exact Nat.le_trans (hle' r (by omega)) hcmp
            · refine ⟨rx, by omega, fun r hr => ?_⟩
              by_cases hrk : r = k' + 1
              · subst hrk; omega
              · exact hle' r (by omega)
      exact hex_max (fun r => pop7 (rowMaskZ7 A r)) 7 (by decide)
    obtain ⟨rx, hrx, hmax⟩ := hmax_ex
    have hM0_ge4 : 4 ≤ pop7 (rowMaskZ7 A rx) := by
      have h0 := hmax 0 (by decide); have h1 := hmax 1 (by decide); have h2 := hmax 2 (by decide)
      have h3 := hmax 3 (by decide); have h4 := hmax 4 (by decide); have h5 := hmax 5 (by decide)
      have h6 := hmax 6 (by decide); omega
    have hM0_le6 : pop7 (rowMaskZ7 A rx) ≤ 6 := by
      have hle7 := pop7_le_7_all (rowMaskZ7 A rx) (rowMaskZ7_lt A rx)
      by_cases h7 : pop7 (rowMaskZ7 A rx) = 7
      · exfalso
        have hfull : ∀ y < 7, A (7 * rx + y) = true := fun y hy => by
          rw [← bit7_rowMaskZ7 A rx y hy]
          exact pop7_eq_7_imp_bit7 (rowMaskZ7 A rx) (rowMaskZ7_lt A rx) h7 y hy
        have hother : ∀ r < 7, r ≠ rx → pop7 (rowMaskZ7 A r) = 0 := by
          intro r hr hne
          have hzero : ∀ y < 7, A (7 * r + y) = false := by
            intro y hy
            cases hAr : A (7 * r + y)
            · rfl
            · exfalso
              let d := (r + 7 - rx) % 7
              have hd1 : 1 ≤ d := by
                dsimp only [d]; by_cases hlt : rx < r
                · rw [show r + 7 - rx = (r - rx) + 7 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
                · rw [Nat.mod_eq_of_lt (by omega)]; omega
              have hr_eq : (rx + d) % 7 = r := by
                dsimp only [d]
                rw [Nat.add_mod rx, Nat.mod_mod, ← Nat.add_mod, show rx + (r + 7 - rx) = r + 7 by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt hr]
              exact hcf rx y d hrx hy hd1 (Nat.mod_lt _ (by decide))
                ⟨hfull y hy, by rw [hr_eq]; exact hAr, hfull ((y + d) % 7) (Nat.mod_lt _ (by decide))⟩
          unfold pop7
          rw [bit7_rowMaskZ7 A r 0 (by decide), bit7_rowMaskZ7 A r 1 (by decide),
              bit7_rowMaskZ7 A r 2 (by decide), bit7_rowMaskZ7 A r 3 (by decide),
              bit7_rowMaskZ7 A r 4 (by decide), bit7_rowMaskZ7 A r 5 (by decide),
              bit7_rowMaskZ7 A r 6 (by decide),
              hzero 0 (by decide), hzero 1 (by decide), hzero 2 (by decide),
              hzero 3 (by decide), hzero 4 (by decide), hzero 5 (by decide), hzero 6 (by decide)]
          rfl
        have hrc : rx = 0 ∨ rx = 1 ∨ rx = 2 ∨ rx = 3 ∨ rx = 4 ∨ rx = 5 ∨ rx = 6 := by omega
        rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [h7, hother 1 (by decide) (by decide), hother 2 (by decide) (by decide),
              hother 3 (by decide) (by decide), hother 4 (by decide) (by decide),
              hother 5 (by decide) (by decide), hother 6 (by decide) (by decide)] at hsum; omega
        · rw [hother 0 (by decide) (by decide), h7, hother 2 (by decide) (by decide),
              hother 3 (by decide) (by decide), hother 4 (by decide) (by decide),
              hother 5 (by decide) (by decide), hother 6 (by decide) (by decide)] at hsum; omega
        · rw [hother 0 (by decide) (by decide), hother 1 (by decide) (by decide), h7,
              hother 3 (by decide) (by decide), hother 4 (by decide) (by decide),
              hother 5 (by decide) (by decide), hother 6 (by decide) (by decide)] at hsum; omega
        · rw [hother 0 (by decide) (by decide), hother 1 (by decide) (by decide),
              hother 2 (by decide) (by decide), h7, hother 4 (by decide) (by decide),
              hother 5 (by decide) (by decide), hother 6 (by decide) (by decide)] at hsum; omega
        · rw [hother 0 (by decide) (by decide), hother 1 (by decide) (by decide),
              hother 2 (by decide) (by decide), hother 3 (by decide) (by decide), h7,
              hother 5 (by decide) (by decide), hother 6 (by decide) (by decide)] at hsum; omega
        · rw [hother 0 (by decide) (by decide), hother 1 (by decide) (by decide),
              hother 2 (by decide) (by decide), hother 3 (by decide) (by decide),
              hother 4 (by decide) (by decide), h7, hother 6 (by decide) (by decide)] at hsum; omega
        · rw [hother 0 (by decide) (by decide), hother 1 (by decide) (by decide),
              hother 2 (by decide) (by decide), hother 3 (by decide) (by decide),
              hother 4 (by decide) (by decide), hother 5 (by decide) (by decide), h7] at hsum; omega
      · omega
    obtain ⟨a, by_, ha1, ha7, hby, hcanon⟩ := mask_orbit_canon (rowMaskZ7_lt A rx) hM0_ge4 hM0_le6
    let B := affineZ7 A a rx by_
    have ⟨hBcf, hBcnt⟩ := affineZ7_preserves A hcf a rx by_ ha1 ha7 hrx hby
    have hB0 : rowMaskZ7 B 0 = affineMask7 a by_ (rowMaskZ7 A rx) := rowMaskZ7_affine_zero A a rx by_ hrx hby
    have hBmax : ∀ r < 7, pop7 (rowMaskZ7 B r) ≤ pop7 (rowMaskZ7 B 0) := by
      intro r _
      rw [pop7_affine_row_eq A a rx by_ r hby ha1 ha7,
          pop7_affine_row_eq A a rx by_ 0 hby ha1 ha7,
          Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt hrx]
      exact hmax _ (Nat.mod_lt _ (by decide))
    have hBsum := pop7_rowMaskZ7_sum B
    have hBge : 23 ≤ pop7 (rowMaskZ7 B 0) + sumRowPops B 1 (initCandsZ7 (rowMaskZ7 B 0)).length := by
      have hlen6 : (initCandsZ7 (rowMaskZ7 B 0)).length = 6 := rfl
      rw [hlen6]
      have hsr : sumRowPops B 1 6 =
          pop7 (rowMaskZ7 B 1) + pop7 (rowMaskZ7 B 2) + pop7 (rowMaskZ7 B 3) +
          pop7 (rowMaskZ7 B 4) + pop7 (rowMaskZ7 B 5) + pop7 (rowMaskZ7 B 6) := by
        simp [sumRowPops]; omega
      rw [hsr]
      dsimp only [B] at hBsum ⊢
      omega
    have hBmem : ∀ (i : Nat) (hi : i < (initCandsZ7 (rowMaskZ7 B 0)).length),
        rowMaskZ7 B (1 + i) ∈ (initCandsZ7 (rowMaskZ7 B 0))[i] := by
      intro i hi
      simp only [initCandsZ7, List.length_map, List.length_cons, List.length_nil] at hi
      have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases hic with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [initCandsZ7, List.getElem_map, List.getElem_cons_zero, List.getElem_cons_succ,
                    List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
         refine ⟨rowMaskZ7_lt B _, ⟨hBmax _ (by decide), ?_⟩, ?_⟩
         · exact compatZ7_of_cornerFree hBcf (by decide) (by decide) (by decide)
         · exact compatZ7_of_cornerFree hBcf (by decide) (by decide) (by decide))
    have htrue := hasSum23Z7_sound hBcf 6 (initCandsZ7 (rowMaskZ7 B 0)) 1 (pop7 (rowMaskZ7 B 0))
      (by simp [initCandsZ7]) (by simp [initCandsZ7]) hBmem hBge
    have hfalse : checkCanonC2Z7 = true := by decide +kernel
    unfold checkCanonC2Z7 at hfalse
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, Bool.not_eq_true'] at hfalse
    rw [hB0] at htrue
    rcases hcanon with hm | hm | hm | hm
    · rw [hm] at htrue; rw [hfalse 15 (Or.inl rfl)] at htrue; cases htrue
    · rw [hm] at htrue; rw [hfalse 23 (Or.inr (Or.inl rfl))] at htrue; cases htrue
    · rw [hm] at htrue; rw [hfalse 31 (Or.inr (Or.inr (Or.inl rfl)))] at htrue; cases htrue
    · rw [hm] at htrue; rw [hfalse 63 (Or.inr (Or.inr (Or.inr rfl)))] at htrue; cases htrue

/-! ### Part 2: Pure-Kernel Exact `r₃(𝔽₅²) = 6` & `r₅(𝔽₅²) = 16` (`F07` / `M17`) -/

def Is3APFreeF5Sq (A : Nat → Bool) : Prop :=
  ∀ x y dx dy : Nat, x < 5 → y < 5 → dx < 5 → dy < 5 → (dx ≠ 0 ∨ dy ≠ 0) →
    ¬ (A (5 * x + y) = true ∧ A (5 * ((x + dx) % 5) + (y + dy) % 5) = true ∧
       A (5 * ((x + 2 * dx) % 5) + (y + 2 * dy) % 5) = true)

def IsLine5FreeF5Sq (A : Nat → Bool) : Prop :=
  ∀ x y dx dy : Nat, x < 5 → y < 5 → dx < 5 → dy < 5 → (dx ≠ 0 ∨ dy ≠ 0) →
    ¬ (A (5 * x + y) = true ∧
       A (5 * ((x + dx) % 5) + (y + dy) % 5) = true ∧
       A (5 * ((x + 2 * dx) % 5) + (y + 2 * dy) % 5) = true ∧
       A (5 * ((x + 3 * dx) % 5) + (y + 3 * dy) % 5) = true ∧
       A (5 * ((x + 4 * dx) % 5) + (y + 4 * dy) % 5) = true)

def linesAG25 : List (List Nat) :=
  (List.range 5).map (fun x => (List.range 5).map (fun y => 5 * x + y)) ++
  (List.range 5).flatMap (fun s =>
    (List.range 5).map (fun c => (List.range 5).map (fun x => 5 * x + (s * x + c) % 5)))

def lineOfPairF5 (u v : Nat) : List Nat :=
  match linesAG25.find? (fun L => L.contains u && L.contains v) with
  | some L => L
  | none => []

def checkAllLineTriplesAre3AP : Bool :=
  linesAG25.all (fun L =>
    L.all (fun p => L.all (fun q => L.all (fun r =>
      if p == q || p == r || q == r then true
      else
        let px := p / 5; let py := p % 5
        let qx := q / 5; let qy := q % 5
        let rx := r / 5; let ry := r % 5
        ((px + rx) % 5 == (2 * qx) % 5 && (py + ry) % 5 == (2 * qy) % 5) ||
        ((px + qx) % 5 == (2 * rx) % 5 && (py + qy) % 5 == (2 * ry) % 5) ||
        ((qx + rx) % 5 == (2 * px) % 5 && (qy + ry) % 5 == (2 * py) % 5)))))

theorem no_three_on_line_of_3APFree {A : Nat → Bool} (hA : Is3APFreeF5Sq A)
    {L : List Nat} (hL : L ∈ linesAG25) {p q r : Nat}
    (hp : p ∈ L) (hq : q ∈ L) (hr : r ∈ L)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ (A p = true ∧ A q = true ∧ A r = true) := by
  have hchk : checkAllLineTriplesAre3AP = true := by decide +kernel
  have hLlt : ∀ u ∈ L, u < 25 := by
    have h25 : linesAG25.all (fun M => M.all (fun u => u < 25)) = true := by decide +kernel
    intro u hu
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h25 L hL) u hu)
  have h3ap : ∀ a b c : Nat, a < 25 → b < 25 → c < 25 → a ≠ b →
      (a / 5 + c / 5) % 5 = (2 * (b / 5)) % 5 →
      (a % 5 + c % 5) % 5 = (2 * (b % 5)) % 5 →
      ¬ (A a = true ∧ A b = true ∧ A c = true) := by
    intro a b c ha hb hc hab hx hy ⟨hAa, hAb, hAc⟩
    let dx := (b / 5 + 5 - a / 5) % 5
    let dy := (b % 5 + 5 - a % 5) % 5
    have hne : dx ≠ 0 ∨ dy ≠ 0 := by
      by_cases hdx : dx = 0
      · right; intro hdy
        have hax : a / 5 = b / 5 := by dsimp only [dx] at hdx; omega
        have hay : a % 5 = b % 5 := by dsimp only [dy] at hdy; omega
        exact hab (by omega)
      · exact Or.inl hdx
    have hb_x : (a / 5 + dx) % 5 = b / 5 := by dsimp only [dx]; omega
    have hb_y : (a % 5 + dy) % 5 = b % 5 := by dsimp only [dy]; omega
    have hc_x : (a / 5 + 2 * dx) % 5 = c / 5 := by dsimp only [dx]; omega
    have hc_y : (a % 5 + 2 * dy) % 5 = c % 5 := by dsimp only [dy]; omega
    have hfa := hA (a / 5) (a % 5) dx dy (by omega) (by omega) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hne
    rw [hb_x, hb_y, hc_x, hc_y,
        show 5 * (a / 5) + a % 5 = a by omega,
        show 5 * (b / 5) + b % 5 = b by omega,
        show 5 * (c / 5) + c % 5 = c by omega] at hfa
    exact hfa ⟨hAa, hAb, hAc⟩
  unfold checkAllLineTriplesAre3AP at hchk
  have hcur := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk L hL) p hp) q hq) r hr
  have hne_b : (p == q || p == r || q == r) = false := by
    simp [beq_false_of_ne hpq, beq_false_of_ne hpr, beq_false_of_ne hqr]
  rw [hne_b] at hcur
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcur
  rintro ⟨hAp, hAq, hAr⟩
  rcases hcur with (⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy⟩
  · exact h3ap p q r (hLlt p hp) (hLlt q hq) (hLlt r hr) hpq hx hy ⟨hAp, hAq, hAr⟩
  · exact h3ap p r q (hLlt p hp) (hLlt r hr) (hLlt q hq) hpr hx hy ⟨hAp, hAr, hAq⟩
  · exact h3ap q p r (hLlt q hq) (hLlt p hp) (hLlt r hr) hpq.symm hx hy ⟨hAq, hAp, hAr⟩

def inv5 (x : Nat) : Nat :=
  if x % 5 == 1 then 1 else if x % 5 == 2 then 3 else if x % 5 == 3 then 2 else 4

def applyAGL5 (a b c d tx ty v : Nat) : Nat :=
  5 * ((a * (v / 5) + b * (v % 5) + tx) % 5) + (c * (v / 5) + d * (v % 5) + ty) % 5

def det5 (a b c d : Nat) : Nat := (a * d + 25 - (b * c) % 5) % 5

def aglPullback (A : Nat → Bool) (a b c d tx ty v : Nat) : Bool :=
  A (applyAGL5 a b c d tx ty v)

theorem mod5_lin_combine (p q u v w : Nat) :
    (p * (u % 5) + q * (v % 5) + w) % 5 = (p * u + q * v + w) % 5 := by
  have h1 : (p * (u % 5)) % 5 = (p * u) % 5 := by rw [Nat.mul_mod p (u % 5) 5, Nat.mod_mod, ← Nat.mul_mod]
  have h2 : (q * (v % 5)) % 5 = (q * v) % 5 := by rw [Nat.mul_mod q (v % 5) 5, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.add_mod _ w 5, Nat.add_mod (p * (u % 5)) (q * (v % 5)) 5, h1, h2,
      ← Nat.add_mod (p * u) (q * v) 5, ← Nat.add_mod (p * u + q * v) w 5]

theorem mod5_lin_step (p q k : Nat) :
    (p % 5 + k * (q % 5)) % 5 = (p + k * q) % 5 := by
  have h2 : (k * (q % 5)) % 5 = (k * q) % 5 := by rw [Nat.mul_mod k (q % 5) 5, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.add_mod (p % 5) _ 5, Nat.mod_mod, h2, ← Nat.add_mod p (k * q) 5]

theorem aglPullback_preserves (A : Nat → Bool) {a b c d tx ty : Nat}
    (ha : a < 5) (hb : b < 5) (hc : c < 5) (hd : d < 5) (htx : tx < 5) (hty : ty < 5)
    (hdet : det5 a b c d ≠ 0) :
    (Is3APFreeF5Sq A → Is3APFreeF5Sq (aglPullback A a b c d tx ty)) ∧
    (IsLine5FreeF5Sq A → IsLine5FreeF5Sq (aglPullback A a b c d tx ty)) ∧
    countN (aglPullback A a b c d tx ty) 25 = countN A 25 := by
  let dt := det5 a b c d
  let idt := inv5 dt
  let ia := (idt * d) % 5
  let ib := (idt * ((5 - b) % 5)) % 5
  let ic := (idt * ((5 - c) % 5)) % 5
  let id_ := (idt * a) % 5
  let itx := (5 - (ia * tx + ib * ty) % 5) % 5
  let ity := (5 - (ic * tx + id_ * ty) % 5) % 5
  have hmat_inv :
      ((ia * a + ib * c) % 5 = 1 ∧ (ia * b + ib * d) % 5 = 0 ∧
       (ic * a + id_ * c) % 5 = 0 ∧ (ic * b + id_ * d) % 5 = 1) ∧
      ((a * ia + b * ic) % 5 = 1 ∧ (a * ib + b * id_) % 5 = 0 ∧
       (c * ia + d * ic) % 5 = 0 ∧ (c * ib + d * id_) % 5 = 1) := by
    have hall : (List.range 5).all (fun a' => (List.range 5).all (fun b' =>
        (List.range 5).all (fun c' => (List.range 5).all (fun d' =>
          let dt' := det5 a' b' c' d'
          if dt' == 0 then true
          else
            let idt' := inv5 dt'
            let ia' := (idt' * d') % 5; let ib' := (idt' * ((5 - b') % 5)) % 5
            let ic' := (idt' * ((5 - c') % 5)) % 5; let id' := (idt' * a') % 5
            ((ia' * a' + ib' * c') % 5 == 1) && ((ia' * b' + ib' * d') % 5 == 0) &&
            ((ic' * a' + id' * c') % 5 == 0) && ((ic' * b' + id' * d') % 5 == 1) &&
            ((a' * ia' + b' * ic') % 5 == 1) && ((a' * ib' + b' * id') % 5 == 0) &&
            ((c' * ia' + d' * ic') % 5 == 0) && ((c' * ib' + d' * id') % 5 == 1))))) = true := by
      decide +kernel
    have hc' := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)) c (List.mem_range.mpr hc)) d (List.mem_range.mpr hd)
    have hne0 : (det5 a b c d == 0) = false := beq_false_of_ne hdet
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc'
    exact ⟨⟨hc'.1.1.1.1.1.1.1, hc'.1.1.1.1.1.1.2, hc'.1.1.1.1.1.2, hc'.1.1.1.1.2⟩,
           ⟨hc'.1.1.1.2, hc'.1.1.2, hc'.1.2, hc'.2⟩⟩
  have hlin_inv1 : ∀ x y : Nat, x < 5 → y < 5 →
      applyAGL5 ia ib ic id_ itx ity (applyAGL5 a b c d tx ty (5 * x + y)) = 5 * x + y := by
    intro x y hx hy
    unfold applyAGL5
    have hX := Nat.mod_lt (a * x + b * y + tx) (by decide : 0 < 5)
    have hY := Nat.mod_lt (c * x + d * y + ty) (by decide : 0 < 5)
    have hd1 : (5 * x + y) / 5 = x ∧ (5 * x + y) % 5 = y := by omega
    have hd2 : (5 * ((a * x + b * y + tx) % 5) + (c * x + d * y + ty) % 5) / 5 = (a * x + b * y + tx) % 5 ∧
               (5 * ((a * x + b * y + tx) % 5) + (c * x + d * y + ty) % 5) % 5 = (c * x + d * y + ty) % 5 := by omega
    rw [hd1.1, hd1.2, hd2.1, hd2.2, mod5_lin_combine, mod5_lin_combine]
    have hfx : (ia * (a * x + b * y + tx) + ib * (c * x + d * y + ty) + itx) % 5 = x := by
      have hre : ia * (a * x + b * y + tx) + ib * (c * x + d * y + ty) + itx =
                 (ia * a + ib * c) * x + (ia * b + ib * d) * y + (ia * tx + ib * ty + itx) := by grind
      have ht0 : (ia * tx + ib * ty + itx) % 5 = 0 := by
        dsimp only [itx]; have := Nat.mod_lt (ia * tx + ib * ty) (by decide : 0 < 5)
        rw [Nat.add_mod (ia * tx + ib * ty) _ 5, Nat.mod_mod, ← Nat.add_mod]; omega
      rw [hre, Nat.add_mod _ (ia * tx + ib * ty + itx) 5, ht0, Nat.add_zero, Nat.mod_mod,
          Nat.add_mod _ _ 5, Nat.mul_mod (ia * a + ib * c) x 5, hmat_inv.1.1,
          Nat.mul_mod (ia * b + ib * d) y 5, hmat_inv.1.2.1, Nat.zero_mul, Nat.zero_mod,
          Nat.add_zero, Nat.one_mul, Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hx]
    have hfy : (ic * (a * x + b * y + tx) + id_ * (c * x + d * y + ty) + ity) % 5 = y := by
      have hre : ic * (a * x + b * y + tx) + id_ * (c * x + d * y + ty) + ity =
                 (ic * a + id_ * c) * x + (ic * b + id_ * d) * y + (ic * tx + id_ * ty + ity) := by grind
      have ht0 : (ic * tx + id_ * ty + ity) % 5 = 0 := by
        dsimp only [ity]; have := Nat.mod_lt (ic * tx + id_ * ty) (by decide : 0 < 5)
        rw [Nat.add_mod (ic * tx + id_ * ty) _ 5, Nat.mod_mod, ← Nat.add_mod]; omega
      rw [hre, Nat.add_mod _ (ic * tx + id_ * ty + ity) 5, ht0, Nat.add_zero, Nat.mod_mod,
          Nat.add_mod _ _ 5, Nat.mul_mod (ic * a + id_ * c) x 5, hmat_inv.1.2.2.1,
          Nat.mul_mod (ic * b + id_ * d) y 5, hmat_inv.1.2.2.2, Nat.zero_mul, Nat.zero_mod,
          Nat.zero_add, Nat.one_mul, Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hy]
    rw [hfx, hfy]
  have hlin_inv2 : ∀ x y : Nat, x < 5 → y < 5 →
      applyAGL5 a b c d tx ty (applyAGL5 ia ib ic id_ itx ity (5 * x + y)) = 5 * x + y := by
    intro x y hx hy
    unfold applyAGL5
    have hX := Nat.mod_lt (ia * x + ib * y + itx) (by decide : 0 < 5)
    have hY := Nat.mod_lt (ic * x + id_ * y + ity) (by decide : 0 < 5)
    have hd1 : (5 * x + y) / 5 = x ∧ (5 * x + y) % 5 = y := by omega
    have hd2 : (5 * ((ia * x + ib * y + itx) % 5) + (ic * x + id_ * y + ity) % 5) / 5 = (ia * x + ib * y + itx) % 5 ∧
               (5 * ((ia * x + ib * y + itx) % 5) + (ic * x + id_ * y + ity) % 5) % 5 = (ic * x + id_ * y + ity) % 5 := by omega
    rw [hd1.1, hd1.2, hd2.1, hd2.2, mod5_lin_combine, mod5_lin_combine]
    have htx_c : (a * itx + b * ity + tx) % 5 = 0 := by
      have h1 : (a * itx + b * ity + tx) % 5 =
                (a * (5 - (ia * tx + ib * ty) % 5) + b * (5 - (ic * tx + id_ * ty) % 5) + tx) % 5 :=
        mod5_lin_combine a b (5 - (ia * tx + ib * ty) % 5) (5 - (ic * tx + id_ * ty) % 5) tx
      have h2 : (a * ((ia * tx + ib * ty) % 5) + b * ((ic * tx + id_ * ty) % 5) + 0) % 5 = tx := by
        rw [mod5_lin_combine, Nat.add_zero]
        have hre : a * (ia * tx + ib * ty) + b * (ic * tx + id_ * ty) =
                   (a * ia + b * ic) * tx + (a * ib + b * id_) * ty := by grind
        rw [hre, Nat.add_mod _ _ 5, Nat.mul_mod (a * ia + b * ic) tx 5, hmat_inv.2.1,
            Nat.mul_mod (a * ib + b * id_) ty 5, hmat_inv.2.2.1, Nat.zero_mul, Nat.zero_mod,
            Nat.add_zero, Nat.one_mul, Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt htx]
      rw [Nat.add_zero] at h2
      have h1' := Nat.mod_lt (ia * tx + ib * ty) (by decide : 0 < 5)
      have h2' := Nat.mod_lt (ic * tx + id_ * ty) (by decide : 0 < 5)
      have hsum : a * (5 - (ia * tx + ib * ty) % 5) + b * (5 - (ic * tx + id_ * ty) % 5) +
                  (a * ((ia * tx + ib * ty) % 5) + b * ((ic * tx + id_ * ty) % 5)) = 5 * (a + b) := by
        have ea : a * (5 - (ia * tx + ib * ty) % 5) + a * ((ia * tx + ib * ty) % 5) = a * 5 := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have eb : b * (5 - (ic * tx + id_ * ty) % 5) + b * ((ic * tx + id_ * ty) % 5) = b * 5 := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
      have hrep : ∀ U V : Nat, V % 5 = tx → (U + tx) % 5 = (U + V) % 5 := fun U V hV => by
        calc (U + tx) % 5 = (U % 5 + tx % 5) % 5 := Nat.add_mod U tx 5
          _ = (U % 5 + (V % 5) % 5) % 5 := by rw [← hV]
          _ = (U % 5 + V % 5) % 5 := by rw [Nat.mod_mod]
          _ = (U + V) % 5 := (Nat.add_mod U V 5).symm
      rw [h1, hrep _ _ h2, hsum, Nat.mul_mod_right]
    have hty_c : (c * itx + d * ity + ty) % 5 = 0 := by
      have h1 : (c * itx + d * ity + ty) % 5 =
                (c * (5 - (ia * tx + ib * ty) % 5) + d * (5 - (ic * tx + id_ * ty) % 5) + ty) % 5 :=
        mod5_lin_combine c d (5 - (ia * tx + ib * ty) % 5) (5 - (ic * tx + id_ * ty) % 5) ty
      have h2 : (c * ((ia * tx + ib * ty) % 5) + d * ((ic * tx + id_ * ty) % 5) + 0) % 5 = ty := by
        rw [mod5_lin_combine, Nat.add_zero]
        have hre : c * (ia * tx + ib * ty) + d * (ic * tx + id_ * ty) =
                   (c * ia + d * ic) * tx + (c * ib + d * id_) * ty := by grind
        rw [hre, Nat.add_mod _ _ 5, Nat.mul_mod (c * ia + d * ic) tx 5, hmat_inv.2.2.2.1,
            Nat.mul_mod (c * ib + d * id_) ty 5, hmat_inv.2.2.2.2, Nat.zero_mul, Nat.zero_mod,
            Nat.zero_add, Nat.one_mul, Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hty]
      rw [Nat.add_zero] at h2
      have h1' := Nat.mod_lt (ia * tx + ib * ty) (by decide : 0 < 5)
      have h2' := Nat.mod_lt (ic * tx + id_ * ty) (by decide : 0 < 5)
      have hsum : c * (5 - (ia * tx + ib * ty) % 5) + d * (5 - (ic * tx + id_ * ty) % 5) +
                  (c * ((ia * tx + ib * ty) % 5) + d * ((ic * tx + id_ * ty) % 5)) = 5 * (c + d) := by
        have ea : c * (5 - (ia * tx + ib * ty) % 5) + c * ((ia * tx + ib * ty) % 5) = c * 5 := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have eb : d * (5 - (ic * tx + id_ * ty) % 5) + d * ((ic * tx + id_ * ty) % 5) = d * 5 := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
      have hrep : ∀ U V : Nat, V % 5 = ty → (U + ty) % 5 = (U + V) % 5 := fun U V hV => by
        calc (U + ty) % 5 = (U % 5 + ty % 5) % 5 := Nat.add_mod U ty 5
          _ = (U % 5 + (V % 5) % 5) % 5 := by rw [← hV]
          _ = (U % 5 + V % 5) % 5 := by rw [Nat.mod_mod]
          _ = (U + V) % 5 := (Nat.add_mod U V 5).symm
      rw [h1, hrep _ _ h2, hsum, Nat.mul_mod_right]
    have hfx : (a * (ia * x + ib * y + itx) + b * (ic * x + id_ * y + ity) + tx) % 5 = x := by
      have hre : a * (ia * x + ib * y + itx) + b * (ic * x + id_ * y + ity) + tx =
                 (a * ia + b * ic) * x + (a * ib + b * id_) * y + (a * itx + b * ity + tx) := by grind
      rw [hre, Nat.add_mod _ (a * itx + b * ity + tx) 5, htx_c, Nat.add_zero, Nat.mod_mod,
          Nat.add_mod _ _ 5, Nat.mul_mod (a * ia + b * ic) x 5, hmat_inv.2.1,
          Nat.mul_mod (a * ib + b * id_) y 5, hmat_inv.2.2.1, Nat.zero_mul, Nat.zero_mod,
          Nat.add_zero, Nat.one_mul, Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hx]
    have hfy : (c * (ia * x + ib * y + itx) + d * (ic * x + id_ * y + ity) + ty) % 5 = y := by
      have hre : c * (ia * x + ib * y + itx) + d * (ic * x + id_ * y + ity) + ty =
                 (c * ia + d * ic) * x + (c * ib + d * id_) * y + (c * itx + d * ity + ty) := by grind
      rw [hre, Nat.add_mod _ (c * itx + d * ity + ty) 5, hty_c, Nat.add_zero, Nat.mod_mod,
          Nat.add_mod _ _ 5, Nat.mul_mod (c * ia + d * ic) x 5, hmat_inv.2.2.2.1,
          Nat.mul_mod (c * ib + d * id_) y 5, hmat_inv.2.2.2.2, Nat.zero_mul, Nat.zero_mod,
          Nat.zero_add, Nat.one_mul, Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hy]
    rw [hfx, hfy]
  have hstep_affine : ∀ x y dx dy k : Nat,
      applyAGL5 a b c d tx ty (5 * ((x + k * dx) % 5) + (y + k * dy) % 5) =
      5 * (((a * x + b * y + tx) % 5 + k * ((a * dx + b * dy) % 5)) % 5) +
          (((c * x + d * y + ty) % 5 + k * ((c * dx + d * dy) % 5)) % 5) := by
    intro x y dx dy k
    unfold applyAGL5
    have hx' := Nat.mod_lt (x + k * dx) (by decide : 0 < 5)
    have hy' := Nat.mod_lt (y + k * dy) (by decide : 0 < 5)
    have hd0 : (5 * ((x + k * dx) % 5) + (y + k * dy) % 5) / 5 = (x + k * dx) % 5 ∧
               (5 * ((x + k * dx) % 5) + (y + k * dy) % 5) % 5 = (y + k * dy) % 5 := by omega
    rw [hd0.1, hd0.2, mod5_lin_combine, mod5_lin_combine, mod5_lin_step, mod5_lin_step]
    have e1 : a * (x + k * dx) + b * (y + k * dy) + tx = (a * x + b * y + tx) + k * (a * dx + b * dy) := by grind
    have e2 : c * (x + k * dx) + d * (y + k * dy) + ty = (c * x + d * y + ty) + k * (c * dx + d * dy) := by grind
    rw [e1, e2]
  have hne_step : ∀ dx dy : Nat, dx < 5 → dy < 5 → (dx ≠ 0 ∨ dy ≠ 0) →
      (a * dx + b * dy) % 5 ≠ 0 ∨ (c * dx + d * dy) % 5 ≠ 0 := by
    intro dx dy hdx hdy hne
    by_cases h1 : (a * dx + b * dy) % 5 = 0
    · right; intro h2
      have h00 := hlin_inv1 0 0 (by decide) (by decide)
      have hdd := hlin_inv1 dx dy hdx hdy
      have hsame : applyAGL5 a b c d tx ty (5 * dx + dy) = applyAGL5 a b c d tx ty (5 * 0 + 0) := by
        unfold applyAGL5
        have hdd' : (5 * dx + dy) / 5 = dx ∧ (5 * dx + dy) % 5 = dy := by omega
        rw [hdd'.1, hdd'.2]; simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_div, Nat.zero_mod]
        rw [Nat.add_mod (a * dx + b * dy) tx 5, h1, Nat.zero_add, Nat.mod_mod,
            Nat.add_mod (c * dx + d * dy) ty 5, h2, Nat.zero_add, Nat.mod_mod]
      rw [hsame, h00] at hdd; omega
    · exact Or.inl h1
  refine ⟨?_, ?_, ?_⟩
  · intro hA x y dx dy hx hy hdx hdy hne ⟨h0, h1, h2⟩
    unfold aglPullback at h0 h1 h2
    have e0 := hstep_affine x y dx dy 0
    have e1 := hstep_affine x y dx dy 1
    have e2 := hstep_affine x y dx dy 2
    simp only [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
               Nat.one_mul, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 5))] at e0 e1
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
    exact hA _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (hne_step dx dy hdx hdy hne) ⟨h0, h1, h2⟩
  · intro hA x y dx dy hx hy hdx hdy hne ⟨h0, h1, h2, h3, h4⟩
    unfold aglPullback at h0 h1 h2 h3 h4
    have e0 := hstep_affine x y dx dy 0
    have e1 := hstep_affine x y dx dy 1
    have e2 := hstep_affine x y dx dy 2
    have e3 := hstep_affine x y dx dy 3
    have e4 := hstep_affine x y dx dy 4
    simp only [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
               Nat.one_mul, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 5))] at e0 e1
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
    exact hA _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (hne_step dx dy hdx hdy hne)
      ⟨h0, h1, h2, h3, h4⟩
  · refine countN_bijection_eq A (aglPullback A a b c d tx ty)
      (applyAGL5 a b c d tx ty) (applyAGL5 ia ib ic id_ itx ity) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro v _; unfold applyAGL5
      have := Nat.mod_lt (a * (v / 5) + b * (v % 5) + tx) (by decide : 0 < 5)
      have := Nat.mod_lt (c * (v / 5) + d * (v % 5) + ty) (by decide : 0 < 5); omega
    · intro u _; unfold applyAGL5
      have := Nat.mod_lt (ia * (u / 5) + ib * (u % 5) + itx) (by decide : 0 < 5)
      have := Nat.mod_lt (ic * (u / 5) + id_ * (u % 5) + ity) (by decide : 0 < 5); omega
    · intro v hv
      have := hlin_inv1 (v / 5) (v % 5) (by omega) (Nat.mod_lt _ (by decide))
      simpa [show 5 * (v / 5) + v % 5 = v by omega] using this
    · intro u hu
      have := hlin_inv2 (u / 5) (u % 5) (by omega) (Nat.mod_lt _ (by decide))
      simpa [show 5 * (u / 5) + u % 5 = u by omega] using this

def hasR3F5List (need : Nat) (step : List Nat → List Nat → Bool) (inL : List Nat) : List Nat → Bool
  | [] => false
  | v :: vs =>
      if vs.length < need then false
      else
        let avail' := vs.filter (fun w => inL.all (fun u => !(lineOfPairF5 u v).contains w))
        step (v :: inL) avail' || hasR3F5List need step inL vs

def hasR3F5 : Nat → List Nat → List Nat → Bool
  | 0, _, _ => true
  | need + 1, inL, avail => hasR3F5List need (hasR3F5 need) inL avail

theorem hasR3F5_sound {A : Nat → Bool} (hA : Is3APFreeF5Sq A) :
    ∀ (need : Nat) (avail inL B : List Nat),
      (∀ u ∈ inL, u < 25 ∧ A u = true) →
      B.Nodup → (∀ b ∈ B, b ∈ avail) → (∀ b ∈ B, b < 25 ∧ A b = true) →
      (∀ b ∈ B, ∀ u ∈ inL, b ≠ u) →
      need ≤ B.length →
      hasR3F5 need inL avail = true := by
  intro need
  induction need with
  | zero => intro _ _ _ _ _ _ _ _ _; rfl
  | succ need ih =>
    intro avail
    induction avail with
    | nil =>
      intro inL B _ _ hsub _ _ hle
      cases B with
      | nil => simp at hle
      | cons b _ => exact absurd (hsub b (List.mem_cons_self ..)) (by simp)
    | cons v vs ihav =>
      intro inL B hin hnd hsub hBA hdisj hle
      have hlen_le := nodup_length_le_of_subset hnd hsub
      simp only [List.length_cons] at hlen_le
      have hnotlt : ¬ (vs.length < need) := by omega
      unfold hasR3F5 hasR3F5List
      simp only [hnotlt, ↓reduceIte, Bool.or_eq_true]
      by_cases hvB : v ∈ B
      · left
        have hvA := hBA v hvB
        refine ih (vs.filter (fun w => inL.all (fun u => !(lineOfPairF5 u v).contains w)))
          (v :: inL) (B.erase v) ?_ (hnd.erase v) ?_ ?_ ?_ ?_
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hvA
          · exact hin u hu'
        · intro b hb
          have hne : b ≠ v := ne_of_mem_erase_nodup hnd hb
          have hbB : b ∈ B := List.mem_of_mem_erase hb
          have hbvs : b ∈ vs := by
            rcases List.mem_cons.mp (hsub b hbB) with rfl | h
            · exact absurd rfl hne
            · exact h
          refine List.mem_filter.mpr ⟨hbvs, List.all_eq_true.mpr (fun u hu => ?_)⟩
          rw [Bool.not_eq_true']
          cases hc : (lineOfPairF5 u v).contains b
          · rfl
          · exfalso
            have huv : u ≠ v := (hdisj v hvB u hu).symm
            have hbu : b ≠ u := hdisj b hbB u hu
            have hfind : ∃ L ∈ linesAG25, u ∈ L ∧ v ∈ L ∧ lineOfPairF5 u v = L := by
              have hpair : (List.range 25).all (fun p => (List.range 25).all (fun q =>
                  if p == q then true
                  else (linesAG25.find? (fun L => L.contains p && L.contains q)).isSome)) = true := by
                decide +kernel
              have hs := List.all_eq_true.mp (List.all_eq_true.mp hpair u (List.mem_range.mpr (hin u hu).1))
                v (List.mem_range.mpr hvA.1)
              rw [beq_false_of_ne huv] at hs
              simp only [Bool.false_eq_true, ↓reduceIte] at hs
              cases hf : linesAG25.find? (fun L => L.contains u && L.contains v) with
              | none => rw [hf] at hs; cases hs
              | some L =>
                have hmemL := List.mem_of_find?_eq_some hf
                have hpred := List.find?_some hf
                simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpred
                exact ⟨L, hmemL, hpred.1, hpred.2, by unfold lineOfPairF5; rw [hf]⟩
            obtain ⟨L, hLmem, huL, hvL, hLeq⟩ := hfind
            rw [hLeq, List.contains_eq_mem, decide_eq_true_eq] at hc
            exact no_three_on_line_of_3APFree hA hLmem huL hvL hc huv hbu.symm hne.symm
              ⟨(hin u hu).2, hvA.2, (hBA b hbB).2⟩
        · intro b hb; exact hBA b (List.mem_of_mem_erase hb)
        · intro b hb u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact ne_of_mem_erase_nodup hnd hb
          · exact hdisj b (List.mem_of_mem_erase hb) u hu'
        · have := List.length_erase_of_mem hvB; omega
      · right
        refine ihav inL B hin hnd ?_ hBA hdisj hle
        intro b hb
        rcases List.mem_cons.mp (hsub b hb) with rfl | h
        · exact absurd hb hvB
        · exact h

def witR3F5List : List Nat := [5, 20, 11, 14, 16, 19]
def witR3F5 (v : Nat) : Bool := witR3F5List.contains v

def check3APFreeF5Sq (A : Nat → Bool) : Bool :=
  (List.range 5).all (fun x => (List.range 5).all (fun y =>
    (List.range 5).all (fun dx => (List.range 5).all (fun dy =>
      if dx == 0 && dy == 0 then true
      else !(A (5 * x + y) && A (5 * ((x + dx) % 5) + (y + dy) % 5) &&
             A (5 * ((x + 2 * dx) % 5) + (y + 2 * dy) % 5))))))

theorem is3APFreeF5Sq_of_check {A : Nat → Bool} (h : check3APFreeF5Sq A = true) :
    Is3APFreeF5Sq A := by
  intro x y dx dy hx hy hdx hdy hne ⟨h1, h2, h3⟩
  unfold check3APFreeF5Sq at h
  have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_range.mpr hx)) y (List.mem_range.mpr hy)) dx (List.mem_range.mpr hdx)) dy (List.mem_range.mpr hdy)
  have h0 : (dx == 0 && dy == 0) = false := by
    rcases hne with h' | h'
    · simp [beq_false_of_ne h']
    · simp [beq_false_of_ne h']
  rw [h0] at hc; simp [h1, h2, h3] at hc

/-- **CROWN THEOREM (`F07` / `M17`): EXACT `r₃(𝔽₅²) = 6`!** -/
theorem exact_r3_f5sq_eq_6 :
    (Is3APFreeF5Sq witR3F5 ∧ countN witR3F5 25 = 6) ∧
    (∀ A : Nat → Bool, Is3APFreeF5Sq A → countN A 25 ≤ 6) := by
  refine ⟨⟨is3APFreeF5Sq_of_check (by decide +kernel), by decide +kernel⟩, ?_⟩
  intro A hA
  by_cases hle : countN A 25 ≤ 6
  · exact hle
  · exfalso
    let S := (List.range 25).filter A
    have hSlen : 7 ≤ S.length := by rw [← countN_eq_filter_range]; omega
    cases hS : S with
    | nil => rw [hS] at hSlen; simp at hSlen
    | cons p0 rest =>
      cases rest with
      | nil => rw [hS] at hSlen; simp at hSlen
      | cons p1 rest' =>
        have hSnd : (p0 :: p1 :: rest').Nodup := hS ▸ List.nodup_range.filter A
        have hp0 : p0 < 25 ∧ A p0 = true := by
          have := List.mem_filter.mp (hS ▸ List.mem_cons_self ..)
          exact ⟨List.mem_range.mp this.1, this.2⟩
        have hp1 : p1 < 25 ∧ A p1 = true := by
          have := List.mem_filter.mp (hS ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
          exact ⟨List.mem_range.mp this.1, this.2⟩
        have hne01 : p0 ≠ p1 := fun h => (List.nodup_cons.mp hSnd).1 (h ▸ List.mem_cons_self ..)
        have hmat : ∃ b d : Nat, b < 5 ∧ d < 5 ∧
            det5 ((p1 / 5 + 5 - p0 / 5) % 5) b ((p1 % 5 + 5 - p0 % 5) % 5) d ≠ 0 := by
          have hall : (List.range 5).all (fun a => (List.range 5).all (fun c =>
              if a == 0 && c == 0 then true
              else (List.range 5).any (fun b => (List.range 5).any (fun d => det5 a b c d != 0)))) = true := by
            decide +kernel
          let a := (p1 / 5 + 5 - p0 / 5) % 5
          let c := (p1 % 5 + 5 - p0 % 5) % 5
          have hac_ne : a ≠ 0 ∨ c ≠ 0 := by
            by_cases ha0 : a = 0
            · right; intro hc0
              have hx : p0 / 5 = p1 / 5 := by dsimp only [a] at ha0; omega
              have hy : p0 % 5 = p1 % 5 := by dsimp only [c] at hc0; omega
              exact hne01 (by omega)
            · exact Or.inl ha0
          have hc' := List.all_eq_true.mp (List.all_eq_true.mp hall a (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
            c (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
          have h0 : (a == 0 && c == 0) = false := by
            rcases hac_ne with h' | h'
            · simp [beq_false_of_ne h']
            · simp [beq_false_of_ne h']
          rw [h0] at hc'
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hc'
          rcases hc' with ⟨b, hb, d, hd, hne⟩
          exact ⟨b, d, hb, hd, hne⟩
        obtain ⟨b, d, hb, hd, hdet⟩ := hmat
        let a := (p1 / 5 + 5 - p0 / 5) % 5
        let c := (p1 % 5 + 5 - p0 % 5) % 5
        let A' := aglPullback A a b c d (p0 / 5) (p0 % 5)
        have ⟨hA'3, _, hA'cnt⟩ := aglPullback_preserves A (tx := p0 / 5) (ty := p0 % 5)
          (Nat.mod_lt _ (by decide)) hb (Nat.mod_lt _ (by decide)) hd
          (by omega) (Nat.mod_lt _ (by decide)) hdet
        have hA'cf := hA'3 hA
        have hA'0 : A' 0 = true := by
          unfold A' aglPullback applyAGL5
          simp only [Nat.zero_div, Nat.zero_mod, Nat.mul_zero, Nat.zero_add,
                     Nat.mod_eq_of_lt (show p0 / 5 < 5 by omega),
                     Nat.mod_eq_of_lt (Nat.mod_lt p0 (by decide : 0 < 5)),
                     show 5 * (p0 / 5) + p0 % 5 = p0 by omega]
          exact hp0.2
        have hA'5 : A' 5 = true := by
          unfold A' aglPullback applyAGL5
          have hx' : (a * 1 + b * 0 + p0 / 5) % 5 = p1 / 5 := by dsimp only [a]; omega
          have hy' : (c * 1 + d * 0 + p0 % 5) % 5 = p1 % 5 := by dsimp only [c]; omega
          have h5d : (5 : Nat) / 5 = 1 ∧ (5 : Nat) % 5 = 0 := by decide
          rw [h5d.1, h5d.2, hx', hy', show 5 * (p1 / 5) + p1 % 5 = p1 by omega]
          exact hp1.2
        let S' := (List.range 25).filter A'
        let B := (S'.erase 0).erase 5
        have hS'nd : S'.Nodup := List.nodup_range.filter A'
        have h0S' : 0 ∈ S' := List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hA'0⟩
        have h5S' : 5 ∈ S' := List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hA'5⟩
        have hBlen : 5 ≤ B.length := by
          have hS'len : 7 ≤ S'.length := by rw [← countN_eq_filter_range, hA'cnt]; omega
          have h5er : 5 ∈ S'.erase 0 := (List.mem_erase_of_ne (by decide)).mpr h5S'
          rw [List.length_erase_of_mem h5er, List.length_erase_of_mem h0S']; omega
        have hBsub : ∀ u ∈ B, u ∈ (List.range 25).filter (fun w => !(lineOfPairF5 0 5).contains w) := by
          intro u hu
          have hu5 : u ≠ 5 := ne_of_mem_erase_nodup (hS'nd.erase 0) hu
          have hu1 := List.mem_of_mem_erase hu
          have hu0 : u ≠ 0 := ne_of_mem_erase_nodup hS'nd hu1
          have huS' := List.mem_filter.mp (List.mem_of_mem_erase hu1)
          refine List.mem_filter.mpr ⟨huS'.1, ?_⟩
          rw [Bool.not_eq_true']
          cases hc' : (lineOfPairF5 0 5).contains u
          · rfl
          · exfalso
            have hL05 : lineOfPairF5 0 5 ∈ linesAG25 ∧ 0 ∈ lineOfPairF5 0 5 ∧ 5 ∈ lineOfPairF5 0 5 := by decide +kernel
            rw [List.contains_eq_mem, decide_eq_true_eq] at hc'
            exact no_three_on_line_of_3APFree hA'cf hL05.1 hL05.2.1 hL05.2.2 hc'
              (by decide) hu0.symm hu5.symm ⟨hA'0, hA'5, huS'.2⟩
        have htrue := hasR3F5_sound hA'cf 5
          ((List.range 25).filter (fun w => !(lineOfPairF5 0 5).contains w)) [0, 5] B
          (fun u hu => by rcases List.mem_cons.mp hu with rfl | hu'; exact ⟨by decide, hA'0⟩; rcases List.mem_cons.mp hu' with rfl | h'; exact ⟨by decide, hA'5⟩; cases h')
          ((hS'nd.erase 0).erase 5) hBsub
          (fun u hu => let hf := List.mem_filter.mp (List.mem_of_mem_erase (List.mem_of_mem_erase hu)); ⟨List.mem_range.mp hf.1, hf.2⟩)
          (fun u hu w hw => by
            have hu5 : u ≠ 5 := ne_of_mem_erase_nodup (hS'nd.erase 0) hu
            have hu0 : u ≠ 0 := ne_of_mem_erase_nodup hS'nd (List.mem_of_mem_erase hu)
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hu0
            · rcases List.mem_cons.mp hw' with rfl | h'; exact hu5; cases h')
          hBlen
        have hfalse : hasR3F5 5 [0, 5] ((List.range 25).filter (fun w => !(lineOfPairF5 0 5).contains w)) = false := by
          decide +kernel
        rw [hfalse] at htrue; cases htrue

/-! ### Part 3: Pure-Kernel Exact Jamison–Brouwer–Schrijver `r₅(𝔽₅²) = 16` (`F07` / `M17`) -/

def IsBlockingAG25 (B : Nat → Bool) : Prop :=
  ∀ L ∈ linesAG25, ∃ p ∈ L, B p = true

theorem blocking_of_line5Free {A : Nat → Bool} (hA : IsLine5FreeF5Sq A) :
    IsBlockingAG25 (fun v => !A v) := by
  intro L hL
  have hL5 : ∀ M ∈ linesAG25, ∃ x y dx dy : Nat, x < 5 ∧ y < 5 ∧ dx < 5 ∧ dy < 5 ∧ (dx ≠ 0 ∨ dy ≠ 0) ∧
      5 * x + y ∈ M ∧ 5 * ((x + dx) % 5) + (y + dy) % 5 ∈ M ∧
      5 * ((x + 2 * dx) % 5) + (y + 2 * dy) % 5 ∈ M ∧
      5 * ((x + 3 * dx) % 5) + (y + 3 * dy) % 5 ∈ M ∧
      5 * ((x + 4 * dx) % 5) + (y + 4 * dy) % 5 ∈ M := by
    have hall : linesAG25.all (fun M =>
      (List.range 5).any (fun x => (List.range 5).any (fun y =>
        (List.range 5).any (fun dx => (List.range 5).any (fun dy =>
          !(dx == 0 && dy == 0) &&
          M.contains (5 * x + y) &&
          M.contains (5 * ((x + dx) % 5) + (y + dy) % 5) &&
          M.contains (5 * ((x + 2 * dx) % 5) + (y + 2 * dy) % 5) &&
          M.contains (5 * ((x + 3 * dx) % 5) + (y + 3 * dy) % 5) &&
          M.contains (5 * ((x + 4 * dx) % 5) + (y + 4 * dy) % 5)))))) = true := by decide +kernel
    intro M hM
    have hc := List.all_eq_true.mp hall M hM
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
               List.contains_eq_mem, decide_eq_true_eq] at hc
    rcases hc with ⟨x, hx, y, hy, dx, hdx, dy, hdy, ⟨⟨⟨⟨⟨hne, m0⟩, m1⟩, m2⟩, m3⟩, m4⟩⟩
    refine ⟨x, y, dx, dy, hx, hy, hdx, hdy, ?_, m0, m1, m2, m3, m4⟩
    by_cases hdx0 : dx = 0
    · right; intro hdy0; subst hdx0 hdy0; simp at hne
    · exact Or.inl hdx0
  obtain ⟨x, y, dx, dy, hx, hy, hdx, hdy, hne, m0, m1, m2, m3, m4⟩ := hL5 L hL
  by_cases c0 : A (5 * x + y) = false
  · exact ⟨_, m0, by simp [c0]⟩
  · by_cases c1 : A (5 * ((x + dx) % 5) + (y + dy) % 5) = false
    · exact ⟨_, m1, by simp [c1]⟩
    · by_cases c2 : A (5 * ((x + 2 * dx) % 5) + (y + 2 * dy) % 5) = false
      · exact ⟨_, m2, by simp [c2]⟩
      · by_cases c3 : A (5 * ((x + 3 * dx) % 5) + (y + 3 * dy) % 5) = false
        · exact ⟨_, m3, by simp [c3]⟩
        · by_cases c4 : A (5 * ((x + 4 * dx) % 5) + (y + 4 * dy) % 5) = false
          · exact ⟨_, m4, by simp [c4]⟩
          · exfalso
            have t0 : A (5 * x + y) = true := by cases h : A _ <;> simp_all
            have t1 : A (5 * ((x + dx) % 5) + (y + dy) % 5) = true := by cases h : A _ <;> simp_all
            have t2 : A (5 * ((x + 2 * dx) % 5) + (y + 2 * dy) % 5) = true := by cases h : A _ <;> simp_all
            have t3 : A (5 * ((x + 3 * dx) % 5) + (y + 3 * dy) % 5) = true := by cases h : A _ <;> simp_all
            have t4 : A (5 * ((x + 4 * dx) % 5) + (y + 4 * dy) % 5) = true := by cases h : A _ <;> simp_all
            exact hA x y dx dy hx hy hdx hdy hne ⟨t0, t1, t2, t3, t4⟩

theorem countN_compl (A : Nat → Bool) (N : Nat) :
    countN A N + countN (fun v => !A v) N = N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [countN]
    by_cases h : A k = true <;> simp [h] <;> omega

def pickMRVLine (avail : List Nat) : List (List Nat) → List Nat → Nat → List Nat
  | [], best, _ => best
  | L :: Ls, best, bestC =>
      let c := (L.filter (fun p => avail.contains p)).length
      if c < bestC then pickMRVLine avail Ls L c
      else pickMRVLine avail Ls best bestC

theorem pickMRVLine_mem (avail : List Nat) :
    ∀ (Ls : List (List Nat)) (best : List Nat) (bestC : Nat),
      pickMRVLine avail Ls best bestC = best ∨ pickMRVLine avail Ls best bestC ∈ Ls := by
  intro Ls
  induction Ls with
  | nil => intro best _; exact Or.inl rfl
  | cons L Ls ih =>
    intro best bestC
    unfold pickMRVLine; dsimp only
    split
    · rcases ih L _ with h | h
      · rw [h]; exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem L h)
    · rcases ih best bestC with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem L h)

def tryLineCands (step : List Nat → List (List Nat) → Bool) (remLines : List (List Nat)) :
    List Nat → List Nat → Bool
  | [], _ => false
  | p :: ps, avail =>
      let avail' := avail.erase p
      step avail' (remLines.filter (fun L => !L.contains p)) ||
        tryLineCands step remLines ps avail'

def hasBlockF5 : Nat → List Nat → List (List Nat) → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | budget + 1, avail, L0 :: Ls =>
      let bestL := pickMRVLine avail Ls L0 (L0.filter (fun p => avail.contains p)).length
      let cands := bestL.filter (fun p => avail.contains p)
      tryLineCands (hasBlockF5 budget) (L0 :: Ls) cands avail

theorem tryLineCands_sound (step : List Nat → List (List Nat) → Bool) (budget : Nat)
    (remLines : List (List Nat))
    (hstep : ∀ (av : List Nat) (rL : List (List Nat)) (S : List Nat),
      S.Nodup → (∀ s ∈ S, s ∈ av) → (∀ L ∈ rL, ∃ p ∈ L, p ∈ S) → S.length ≤ budget → step av rL = true) :
    ∀ (cands av S : List Nat),
      S.Nodup → (∀ s ∈ S, s ∈ av) → (∀ L ∈ remLines, ∃ p ∈ L, p ∈ S) →
      S.length ≤ budget + 1 → (∃ p ∈ cands, p ∈ S) →
      tryLineCands step remLines cands av = true := by
  intro cands
  induction cands with
  | nil => intro _ _ _ _ _ _ ⟨_, h, _⟩; cases h
  | cons p ps ih =>
    intro av S hnd hsub hhit hlen ⟨w, hwC, hwS⟩
    unfold tryLineCands
    rw [Bool.or_eq_true]
    by_cases hpS : p ∈ S
    · left
      refine hstep (av.erase p) (remLines.filter (fun L => !L.contains p)) (S.erase p)
        (hnd.erase p) ?_ ?_ ?_
      · intro s hs
        exact (List.mem_erase_of_ne (ne_of_mem_erase_nodup hnd hs)).mpr (hsub s (List.mem_of_mem_erase hs))
      · intro L hL
        have hLf := List.mem_filter.mp hL
        obtain ⟨q, hqL, hqS⟩ := hhit L hLf.1
        have hqp : q ≠ p := by
          intro heq; subst heq
          have hct : L.contains q = true := by rw [List.contains_eq_mem, decide_eq_true_eq]; exact hqL
          have hnct := hLf.2; rw [hct] at hnct; cases hnct
        exact ⟨q, hqL, (List.mem_erase_of_ne hqp).mpr hqS⟩
      · have := List.length_erase_of_mem hpS; omega
    · right
      have hwps : w ∈ ps := by
        rcases List.mem_cons.mp hwC with rfl | h
        · exact absurd hwS hpS
        · exact h
      refine ih (av.erase p) S hnd ?_ hhit hlen ⟨w, hwps, hwS⟩
      intro s hs
      have hne : s ≠ p := fun h => hpS (h ▸ hs)
      exact (List.mem_erase_of_ne hne).mpr (hsub s hs)

theorem hasBlockF5_sound :
    ∀ (budget : Nat) (avail : List Nat) (remLines : List (List Nat)) (S : List Nat),
      S.Nodup → (∀ s ∈ S, s ∈ avail) → (∀ L ∈ remLines, ∃ p ∈ L, p ∈ S) →
      S.length ≤ budget →
      hasBlockF5 budget avail remLines = true := by
  intro budget
  induction budget with
  | zero =>
    intro avail remLines S _ _ hhit hlen
    cases remLines with
    | nil => rfl
    | cons L0 _ =>
      obtain ⟨p, _, hpS⟩ := hhit L0 (List.mem_cons_self ..)
      have hpos : 0 < S.length := List.length_pos_of_mem hpS
      omega
  | succ budget ih =>
    intro avail remLines S hnd hsub hhit hlen
    cases remLines with
    | nil => rfl
    | cons L0 Ls =>
      unfold hasBlockF5
      dsimp only
      let bestL := pickMRVLine avail Ls L0 (L0.filter (fun p => avail.contains p)).length
      have hbestMem : bestL ∈ L0 :: Ls := by
        rcases pickMRVLine_mem avail Ls L0 (L0.filter (fun p => avail.contains p)).length with h | h
        · exact h ▸ List.mem_cons_self ..
        · exact List.mem_cons_of_mem L0 h
      obtain ⟨p, hpL, hpS⟩ := hhit bestL hbestMem
      have hpC : p ∈ bestL.filter (fun q => avail.contains q) :=
        List.mem_filter.mpr ⟨hpL, by rw [List.contains_eq_mem, decide_eq_true_eq]; exact hsub p hpS⟩
      exact tryLineCands_sound (hasBlockF5 budget) budget (L0 :: Ls) ih
        (bestL.filter (fun q => avail.contains q)) avail S hnd hsub hhit hlen ⟨p, hpC, hpS⟩

def witR5F5 (v : Nat) : Bool := (v / 5 != 0) && (v % 5 != 0)

def checkLine5FreeF5Sq (A : Nat → Bool) : Bool :=
  (List.range 5).all (fun x => (List.range 5).all (fun y =>
    (List.range 5).all (fun dx => (List.range 5).all (fun dy =>
      if dx == 0 && dy == 0 then true
      else !(A (5 * x + y) &&
             A (5 * ((x + dx) % 5) + (y + dy) % 5) &&
             A (5 * ((x + 2 * dx) % 5) + (y + 2 * dy) % 5) &&
             A (5 * ((x + 3 * dx) % 5) + (y + 3 * dy) % 5) &&
             A (5 * ((x + 4 * dx) % 5) + (y + 4 * dy) % 5))))))

theorem isLine5FreeF5Sq_of_check {A : Nat → Bool} (h : checkLine5FreeF5Sq A = true) :
    IsLine5FreeF5Sq A := by
  intro x y dx dy hx hy hdx hdy hne ⟨h0, h1, h2, h3, h4⟩
  unfold checkLine5FreeF5Sq at h
  have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h x (List.mem_range.mpr hx)) y (List.mem_range.mpr hy)) dx (List.mem_range.mpr hdx)) dy (List.mem_range.mpr hdy)
  have h0' : (dx == 0 && dy == 0) = false := by
    rcases hne with h' | h'
    · simp [beq_false_of_ne h']
    · simp [beq_false_of_ne h']
  rw [h0'] at hc; simp [h0, h1, h2, h3, h4] at hc

/-- **CROWN THEOREM (`F07` / `M17`): EXACT JAMISON–BROUWER–SCHRIJVER `r₅(𝔽₅²) = 16`!** -/
theorem exact_r5_f5sq_eq_16 :
    (IsLine5FreeF5Sq witR5F5 ∧ countN witR5F5 25 = 16) ∧
    (∀ A : Nat → Bool, IsLine5FreeF5Sq A → countN A 25 ≤ 16) := by
  refine ⟨⟨isLine5FreeF5Sq_of_check (by decide +kernel), by decide +kernel⟩, ?_⟩
  intro A hA
  by_cases hle : countN A 25 ≤ 16
  · exact hle
  · exfalso
    let B := fun v => !A v
    have hBlk : IsBlockingAG25 B := blocking_of_line5Free hA
    have hBcnt : countN B 25 ≤ 8 := by dsimp only [B]; have := countN_compl A 25; omega
    have hL0mem : (List.range 5).map (fun y => 5 * 0 + y) ∈ linesAG25 := by decide +kernel
    obtain ⟨p0, hp0L, hp0B⟩ := hBlk _ hL0mem
    have hp0lt : p0 < 25 := by
      rcases List.mem_map.mp hp0L with ⟨y, hy, rfl⟩; have := List.mem_range.mp hy; omega
    have hex1 : ∃ p1 < 25, B p1 = true ∧ p1 ≠ p0 := by
      have hmiss : ∀ u < 25, ∃ L ∈ linesAG25, u ∉ L := by
        have hall : (List.range 25).all (fun u => linesAG25.any (fun L => !L.contains u)) = true := by decide +kernel
        intro u hu
        have hc := List.all_eq_true.mp hall u (List.mem_range.mpr hu)
        simp only [List.any_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
        exact hc
      obtain ⟨Lm, hLm, hp0not⟩ := hmiss p0 hp0lt
      obtain ⟨p1, hp1L, hp1B⟩ := hBlk Lm hLm
      have hp1lt : p1 < 25 := by
        have h25 : linesAG25.all (fun M => M.all (fun u => u < 25)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h25 Lm hLm) p1 hp1L)
      exact ⟨p1, hp1lt, hp1B, fun heq => hp0not (heq ▸ hp1L)⟩
    obtain ⟨p1, hp1lt, hp1B, hne01⟩ := hex1
    have hex2 : ∃ p2 < 25, B p2 = true ∧
        det5 ((p1 / 5 + 5 - p0 / 5) % 5) ((p2 / 5 + 5 - p0 / 5) % 5)
             ((p1 % 5 + 5 - p0 % 5) % 5) ((p2 % 5 + 5 - p0 % 5) % 5) ≠ 0 := by
      have hpar : ∀ u < 25, ∀ v < 25, u ≠ v →
          ∃ L ∈ linesAG25, ∀ w ∈ L,
            det5 ((v / 5 + 5 - u / 5) % 5) ((w / 5 + 5 - u / 5) % 5)
                 ((v % 5 + 5 - u % 5) % 5) ((w % 5 + 5 - u % 5) % 5) ≠ 0 := by
        have hall : (List.range 25).all (fun u => (List.range 25).all (fun v =>
            if u == v then true
            else linesAG25.any (fun L => L.all (fun w =>
              det5 ((v / 5 + 5 - u / 5) % 5) ((w / 5 + 5 - u / 5) % 5)
                   ((v % 5 + 5 - u % 5) % 5) ((w % 5 + 5 - u % 5) % 5) != 0)))) = true := by
          decide +kernel
        intro u hu v hv huv
        have hc := List.all_eq_true.mp (List.all_eq_true.mp hall u (List.mem_range.mpr hu)) v (List.mem_range.mpr hv)
        rw [beq_false_of_ne huv] at hc
        simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hc
        exact hc
      obtain ⟨Lp, hLp, hdetLp⟩ := hpar p0 hp0lt p1 hp1lt hne01.symm
      obtain ⟨p2, hp2L, hp2B⟩ := hBlk Lp hLp
      have hp2lt : p2 < 25 := by
        have h25 : linesAG25.all (fun M => M.all (fun u => u < 25)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h25 Lp hLp) p2 hp2L)
      exact ⟨p2, hp2lt, hp2B, hdetLp p2 hp2L⟩
    obtain ⟨p2, hp2lt, hp2B, hdet⟩ := hex2
    let a := (p1 / 5 + 5 - p0 / 5) % 5
    let b := (p2 / 5 + 5 - p0 / 5) % 5
    let c := (p1 % 5 + 5 - p0 % 5) % 5
    let d := (p2 % 5 + 5 - p0 % 5) % 5
    let A' := aglPullback A a b c d (p0 / 5) (p0 % 5)
    have ⟨_, hA'5, hA'cnt⟩ := aglPullback_preserves A (tx := p0 / 5) (ty := p0 % 5)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega) (Nat.mod_lt _ (by decide)) hdet
    have hBlk' : IsBlockingAG25 (fun v => !A' v) := blocking_of_line5Free (hA'5 hA)
    let B' := fun v => !A' v
    have hB'0 : B' 0 = true := by
      unfold B' A' aglPullback applyAGL5
      simp only [Nat.zero_div, Nat.zero_mod, Nat.mul_zero, Nat.zero_add,
                 Nat.mod_eq_of_lt (show p0 / 5 < 5 by omega),
                 Nat.mod_eq_of_lt (Nat.mod_lt p0 (by decide : 0 < 5)),
                 show 5 * (p0 / 5) + p0 % 5 = p0 by omega]
      exact hp0B
    have hB'5 : B' 5 = true := by
      unfold B' A' aglPullback applyAGL5
      have hx' : (a * 1 + b * 0 + p0 / 5) % 5 = p1 / 5 := by dsimp only [a]; omega
      have hy' : (c * 1 + d * 0 + p0 % 5) % 5 = p1 % 5 := by dsimp only [c]; omega
      have h5d : (5 : Nat) / 5 = 1 ∧ (5 : Nat) % 5 = 0 := by decide
      rw [h5d.1, h5d.2, hx', hy', show 5 * (p1 / 5) + p1 % 5 = p1 by omega]
      exact hp1B
    have hB'1 : B' 1 = true := by
      unfold B' A' aglPullback applyAGL5
      have hx' : (a * 0 + b * 1 + p0 / 5) % 5 = p2 / 5 := by dsimp only [b]; omega
      have hy' : (c * 0 + d * 1 + p0 % 5) % 5 = p2 % 5 := by dsimp only [d]; omega
      have h1d : (1 : Nat) / 5 = 0 ∧ (1 : Nat) % 5 = 1 := by decide
      rw [h1d.1, h1d.2, hx', hy', show 5 * (p2 / 5) + p2 % 5 = p2 by omega]
      exact hp2B
    let SB' := (List.range 25).filter B'
    have hSB'nd : SB'.Nodup := List.nodup_range.filter B'
    have hSB'len : SB'.length ≤ 8 := by
      rw [← countN_eq_filter_range]
      have hcmp := countN_compl A' 25
      change countN A' 25 + countN B' 25 = 25 at hcmp
      change countN A' 25 = countN A 25 at hA'cnt
      omega
    let Srem := ((SB'.erase 0).erase 1).erase 5
    have h0S : 0 ∈ SB' := List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hB'0⟩
    have h1S : 1 ∈ SB'.erase 0 := (List.mem_erase_of_ne (by decide)).mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hB'1⟩)
    have h5S : 5 ∈ (SB'.erase 0).erase 1 :=
      (List.mem_erase_of_ne (by decide)).mpr ((List.mem_erase_of_ne (by decide)).mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hB'5⟩))
    have hSrem_len : Srem.length ≤ 5 := by
      have h1 := List.length_erase_of_mem h5S
      have h2 := List.length_erase_of_mem h1S
      have h3 := List.length_erase_of_mem h0S
      have hpos1 : 0 < (SB'.erase 0).length := List.length_pos_of_mem h1S
      have hpos2 : 0 < ((SB'.erase 0).erase 1).length := List.length_pos_of_mem h5S
      dsimp only [Srem]; omega
    let av0 := (List.range 25).filter (fun v => v != 0 && v != 1 && v != 5)
    let remL0 := linesAG25.filter (fun L => !L.contains 0 && !L.contains 1 && !L.contains 5)
    have hSrem_sub : ∀ s ∈ Srem, s ∈ av0 := by
      intro s hs
      have hs5 : s ≠ 5 := ne_of_mem_erase_nodup ((hSB'nd.erase 0).erase 1) hs
      have hs1' := List.mem_of_mem_erase hs
      have hs1 : s ≠ 1 := ne_of_mem_erase_nodup (hSB'nd.erase 0) hs1'
      have hs0' := List.mem_of_mem_erase hs1'
      have hs0 : s ≠ 0 := ne_of_mem_erase_nodup hSB'nd hs0'
      have hsSB := List.mem_filter.mp (List.mem_of_mem_erase hs0')
      exact List.mem_filter.mpr ⟨hsSB.1, by simp [hs0, hs1, hs5]⟩
    have hSrem_hit : ∀ L ∈ remL0, ∃ p ∈ L, p ∈ Srem := by
      intro L hL
      have hLf := List.mem_filter.mp hL
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hLf
      obtain ⟨p, hpL, hpB'⟩ := hBlk' L hLf.1
      have hplt : p < 25 := by
        have h25 : linesAG25.all (fun M => M.all (fun u => u < 25)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h25 L hLf.1) p hpL)
      have hp0 : p ≠ 0 := fun h => hLf.2.1.1 (h ▸ hpL)
      have hp1 : p ≠ 1 := fun h => hLf.2.1.2 (h ▸ hpL)
      have hp5 : p ≠ 5 := fun h => hLf.2.2 (h ▸ hpL)
      refine ⟨p, hpL, (List.mem_erase_of_ne hp5).mpr ((List.mem_erase_of_ne hp1).mpr
        ((List.mem_erase_of_ne hp0).mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hplt, hpB'⟩)))⟩
    have htrue := hasBlockF5_sound 5 av0 remL0 Srem (((hSB'nd.erase 0).erase 1).erase 5)
      hSrem_sub hSrem_hit hSrem_len
    have hfalse : hasBlockF5 5 ((List.range 25).filter (fun v => v != 0 && v != 1 && v != 5))
        (linesAG25.filter (fun L => !L.contains 0 && !L.contains 1 && !L.contains 5)) = false := by
      decide +kernel
    rw [hfalse] at htrue; cases htrue

end TenFrontiers.ExactExtremalsF07
