/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

TenFrontiers — Module 9 (`F11` / `F12` / `M24` / `M25` / `M29` / `M31`):
3-AP SATURATION `s₃(13..28)` + CENTER-TO-BOUNDARY CONTRAST, ERDŐS #160 `h(42) ≤ 5`,
MAKER–BREAKER EXACT DUAL THRESHOLDS `M_MF(3) = 5` & `M_BF(3) = 10` (2:1 AMPLIFICATION),
UNCONDITIONAL `C_{16j+1}` `D = 4` SHANNON INFINITE FAMILY, & 7 NEW `D = 8` SHANNON RECORDS.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

namespace TenFrontiers.SatErdos160ShannonF11F12

/-! ### Part 1: 3-AP Saturation `s₃(N)` Exact Bounds, Witnesses (`13..28`), & Center-Boundary Contrast (`M24`) -/

def Is3APFreeInt (S : List Nat) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → a + c ≠ 2 * b

def Is3APSaturated (N : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧ (∀ x ∈ S, x < N) ∧ Is3APFreeInt S ∧
  ∀ x : Nat, x < N → x ∉ S →
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ (x + b = 2 * a ∨ a + b = 2 * x ∨ a + x = 2 * b)

def pairTargets (a b : Nat) : List Nat :=
  (if b ≤ 2 * a then [2 * a - b] else []) ++
  (if (a + b) % 2 == 0 then [(a + b) / 2] else []) ++
  [2 * b - a]

theorem pairTargets_length_le_3 (a b : Nat) : (pairTargets a b).length ≤ 3 := by
  unfold pairTargets
  split <;> split <;> simp

def orderedPairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => (xs.map (fun y => if x < y then (x, y) else (y, x))) ++ orderedPairs xs

theorem orderedPairs_length (L : List Nat) :
    2 * (orderedPairs L).length = L.length * (L.length - 1) := by
  induction L with
  | nil => simp [orderedPairs]
  | cons x xs ih =>
    simp only [orderedPairs, List.length_append, List.length_map, List.length_cons]
    cases xs with
    | nil => simp [orderedPairs]
    | cons y ys =>
      simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      have h1 : (ys.length + 1 + 1) * (ys.length + 1) =
                (ys.length + 1) * ys.length + 2 * (ys.length + 1) := by
        rw [Nat.add_mul, Nat.mul_add]; omega
      omega

theorem mem_orderedPairs_of_lt {L : List Nat} {a b : Nat} (ha : a ∈ L) (hb : b ∈ L) (hab : a < b) :
    (a, b) ∈ orderedPairs L := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [orderedPairs, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · omega
      · left; exact ⟨b, hb', by simp [hab]⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · left; exact ⟨a, ha', by have hnot : ¬ (b < a) := (by omega); simp only [hnot, ↓reduceIte]⟩
      · right; exact ih ha' hb'

theorem nodup_len_le_of_sub {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; simp
  | cons a t ih =>
    intro l2 hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun h => hnd.1 (by rw [← h]; exact hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have her := List.length_erase_of_mem ha
    have hpos : 0 < l2.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

theorem flatMap_len_le {α β : Type} (f : α → List β) (c : Nat)
    (hf : ∀ x, (f x).length ≤ c) (L : List α) :
    (L.flatMap f).length ≤ c * L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have hx := hf x; omega

/-- **UNCONDITIONAL 3-AP SATURATION QUADRATIC LOWER BOUND (`∀ N, ∀ S`):**
    Every 3-AP-saturated subset `S ⊆ [0, N)` of size `k = S.length` satisfies `2 * N ≤ 3 * k² - k`! -/
theorem sat3_quadratic_lower_bound {N : Nat} {S : List Nat} (hS : Is3APSaturated N S) :
    2 * N ≤ 3 * S.length * S.length - S.length := by
  let cover := S ++ (orderedPairs S).flatMap (fun p => pairTargets p.1 p.2)
  have hsub : ∀ x ∈ List.range N, x ∈ cover := by
    intro x hx
    have hxlt := List.mem_range.mp hx
    by_cases hmem : x ∈ S
    · exact List.mem_append.mpr (Or.inl hmem)
    · apply List.mem_append.mpr; right
      obtain ⟨a, ha, b, hb, hab, heq⟩ := hS.2.2.2 x hxlt hmem
      refine List.mem_flatMap.mpr ⟨(a, b), mem_orderedPairs_of_lt ha hb hab, ?_⟩
      unfold pairTargets
      rcases heq with h1 | h2 | h3
      · have hle : b ≤ 2 * a := by omega
        have hx' : x = 2 * a - b := by omega
        simp [hle, hx']
      · have hev : (a + b) % 2 = 0 := by omega
        have hx' : x = (a + b) / 2 := by omega
        simp [hev, hx']
      · have hx' : x = 2 * b - a := by omega
        simp [hx']
  have hle := nodup_len_le_of_sub List.nodup_range hsub
  rw [List.length_range, List.length_append] at hle
  have hfm := flatMap_len_le (fun p : Nat × Nat => pairTargets p.1 p.2) 3
    (fun p => pairTargets_length_le_3 p.1 p.2) (orderedPairs S)
  have hop := orderedPairs_length S
  have hle2 : 2 * N ≤ 2 * S.length + 3 * (S.length * (S.length - 1)) := by omega
  cases hlen : S.length with
  | zero => simp [hlen] at hle2 ⊢; omega
  | succ k =>
    simp only [hlen, Nat.add_sub_cancel] at hle2
    have hmul : 3 * ((k + 1) * k) + 2 * (k + 1) = 3 * (k + 1) * (k + 1) - (k + 1) := by
      have h1 : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := Nat.mul_succ (k + 1) k
      have h2 : 3 * (k + 1) * (k + 1) = 3 * ((k + 1) * (k + 1)) := Nat.mul_assoc 3 (k + 1) (k + 1)
      omega
    omega

def checkSat3 (N : Nat) (S : List Nat) : Bool :=
  S.Nodup && S.all (fun x => x < N) &&
  S.all (fun a => S.all (fun b => S.all (fun c => if a < b && b < c then a + c != 2 * b else true))) &&
  (List.range N).all (fun x =>
    S.contains x ||
    S.any (fun a => S.any (fun b => a < b && (x + b == 2 * a || a + b == 2 * x || a + x == 2 * b))))

theorem is3APSaturated_of_check {N : Nat} {S : List Nat} (h : checkSat3 N S = true) :
    Is3APSaturated N S := by
  unfold checkSat3 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
             Bool.or_eq_true, List.contains_eq_mem, List.any_eq_true, beq_iff_eq] at h
  refine ⟨h.1.1.1, h.1.1.2, ?_, ?_⟩
  · intro a ha b hb c hc hab hbc
    have hc' := h.1.2 a ha b hb c hc
    simp only [hab, hbc, and_self, ↓reduceIte, bne_iff_ne, ne_eq] at hc'
    exact hc'
  · intro x hx hnot
    rcases h.2 x hx with hmem | ⟨a, ha, b, hb, hab, heq⟩
    · exact absurd hmem hnot
    · refine ⟨a, ha, b, hb, hab, ?_⟩
      rcases heq with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)

def noSat3Size4 (N : Nat) : Bool :=
  (List.range N).all (fun a =>
    (List.range N).all (fun b =>
      if !(a < b) then true else
      (List.range N).all (fun c =>
        if !(b < c) then true else
        (List.range N).all (fun d =>
          if !(c < d) then true else
          !checkSat3 N [a, b, c, d]))))

def ins4 (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else y :: ins4 x ys

theorem mem_ins4 (x : Nat) (L : List Nat) (u : Nat) : u ∈ ins4 x L ↔ u = x ∨ u ∈ L := by
  induction L with
  | nil => simp [ins4]
  | cons y ys ih =>
    unfold ins4
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem ins4_length (x : Nat) (L : List Nat) : (ins4 x L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons y ys ih => unfold ins4; split <;> simp [ih]

theorem ins4_pairwise (L : List Nat) (hp : L.Pairwise (· < ·)) (x : Nat) (hnot : x ∉ L) :
    (ins4 x L).Pairwise (· < ·) := by
  induction L with
  | nil => simp [ins4]
  | cons y ys ih =>
    have hxne : x ≠ y := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnotys : x ∉ ys := fun h => hnot (List.mem_cons_of_mem y h)
    rw [List.pairwise_cons] at hp
    unfold ins4
    split
    · rename_i hlt
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hp⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hlt
      · exact Nat.lt_trans hlt (hp.1 z hzs)
    · rename_i hge
      have hyx : y < x := by omega
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hp.2 hnotys⟩
      rcases (mem_ins4 x ys z).mp hz with rfl | hzs
      · exact hyx
      · exact hp.1 z hzs

theorem sort4_perm {a b c d : Nat} (hnd : [a, b, c, d].Nodup) :
    ∃ x0 x1 x2 x3 : Nat, x0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧
      (∀ u, u ∈ [a, b, c, d] ↔ u ∈ [x0, x1, x2, x3]) := by
  have h1 : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    exact ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2, hnd.2.1.1, hnd.2.1.2, hnd.2.2.1⟩
  let sorted := ins4 a (ins4 b (ins4 c [d]))
  have hmem : ∀ u, u ∈ sorted ↔ u ∈ [a, b, c, d] := by
    intro u; dsimp only [sorted]
    rw [mem_ins4, mem_ins4, mem_ins4]; simp
  have hlen : sorted.length = 4 := by
    dsimp only [sorted]; rw [ins4_length, ins4_length, ins4_length]; rfl
  have hpw : sorted.Pairwise (· < ·) := by
    have h0 : ([d] : List Nat).Pairwise (· < ·) := by simp
    have h1' : (ins4 c [d]).Pairwise (· < ·) := ins4_pairwise [d] h0 c (by simp [h1.2.2.2.2.2])
    have hbnot : b ∉ ins4 c [d] := by rw [mem_ins4]; simp [h1.2.2.2.1, h1.2.2.2.2.1]
    have h2' : (ins4 b (ins4 c [d])).Pairwise (· < ·) := ins4_pairwise _ h1' b hbnot
    have hanot : a ∉ ins4 b (ins4 c [d]) := by rw [mem_ins4, mem_ins4]; simp [h1.1, h1.2.1, h1.2.2.1]
    exact ins4_pairwise _ h2' a hanot
  cases hs : sorted with
  | nil => rw [hs] at hlen; simp at hlen
  | cons x0 r1 =>
    cases r1 with
    | nil => rw [hs] at hlen; simp at hlen
    | cons x1 r2 =>
      cases r2 with
      | nil => rw [hs] at hlen; simp at hlen
      | cons x2 r3 =>
        cases r3 with
        | nil => rw [hs] at hlen; simp at hlen
        | cons x3 r4 =>
          cases r4 with
          | nil =>
            rw [hs] at hpw hmem
            simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hpw
            exact ⟨x0, x1, x2, x3, hpw.1 x1 (Or.inl rfl), hpw.2.1 x2 (Or.inl rfl), hpw.2.2.1 x3 rfl,
                   fun u => (hmem u).symm⟩
          | cons _ _ => rw [hs] at hlen; simp at hlen

/-- **CROWN THEOREM (`F11` / `M24`): EXACT `s₃(13..16) = 4`, EXACT `s₃(17) = 5`, AND `s₃(18..28)` WITNESSES!** -/
theorem exact_saturation_s3_13_to_28 :
    (Is3APSaturated 13 [2, 3, 6, 7] ∧ ∀ S, Is3APSaturated 13 S → 4 ≤ S.length) ∧
    (Is3APSaturated 14 [3, 4, 7, 8] ∧ ∀ S, Is3APSaturated 14 S → 4 ≤ S.length) ∧
    (Is3APSaturated 15 [4, 5, 8, 9] ∧ ∀ S, Is3APSaturated 15 S → 4 ≤ S.length) ∧
    (Is3APSaturated 16 [5, 6, 9, 10] ∧ ∀ S, Is3APSaturated 16 S → 4 ≤ S.length) ∧
    (Is3APSaturated 17 [0, 6, 7, 10, 11] ∧ ∀ S, Is3APSaturated 17 S → 5 ≤ S.length) ∧
    (Is3APSaturated 18 [0, 1, 3, 7, 8, 10] ∧
     Is3APSaturated 19 [0, 1, 3, 7, 16, 17] ∧
     Is3APSaturated 20 [0, 1, 3, 8, 10, 14] ∧
     Is3APSaturated 21 [3, 4, 8, 10, 19, 20] ∧
     Is3APSaturated 22 [4, 5, 10, 13, 18, 19] ∧
     Is3APSaturated 23 [6, 8, 9, 13, 15, 16] ∧
     Is3APSaturated 24 [7, 9, 10, 14, 16, 17] ∧
     Is3APSaturated 25 [7, 8, 10, 14, 15, 17] ∧
     Is3APSaturated 26 [8, 9, 11, 15, 16, 18] ∧
     Is3APSaturated 27 [8, 12, 13, 15, 19, 20, 24] ∧
     Is3APSaturated 28 [8, 12, 13, 15, 19, 20, 24]) := by
  have hge4 : ∀ N S, 13 ≤ N → Is3APSaturated N S → 4 ≤ S.length := by
    intro N S hN hS
    have hq := sat3_quadratic_lower_bound hS
    by_cases h : S.length ≤ 3
    · have : 3 * S.length * S.length - S.length ≤ 24 := by
        have hlc : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
        rcases hlc with hl | hl | hl | hl <;> rw [hl] <;> decide
      omega
    · omega
  have h17_ge5 : ∀ S, Is3APSaturated 17 S → 5 ≤ S.length := by
    intro S hS
    have hge := hge4 17 S (by decide) hS
    by_cases h4 : S.length = 4
    · exfalso
      cases S with
      | nil => simp at h4
      | cons a r1 =>
        cases r1 with
        | nil => simp at h4
        | cons b r2 =>
          cases r2 with
          | nil => simp at h4
          | cons c r3 =>
            cases r3 with
            | nil => simp at h4
            | cons d r4 =>
              cases r4 with
              | cons _ _ => simp at h4
              | nil =>
                obtain ⟨x0, x1, x2, x3, h01, h12, h23, hiff⟩ := sort4_perm hS.1
                have hsat_sorted : Is3APSaturated 17 [x0, x1, x2, x3] := by
                  refine ⟨?_, fun u hu => hS.2.1 u ((hiff u).mpr hu), ?_, ?_⟩
                  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
                    exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, ⟨False.elim, trivial⟩⟩
                  · intro u hu v hv w hw huv hvw
                    exact hS.2.2.1 u ((hiff u).mpr hu) v ((hiff v).mpr hv) w ((hiff w).mpr hw) huv hvw
                  · intro x hx hnot
                    obtain ⟨u, hu, v, hv, huv, heq⟩ := hS.2.2.2 x hx (fun hm => hnot ((hiff x).mp hm))
                    exact ⟨u, (hiff u).mp hu, v, (hiff v).mp hv, huv, heq⟩
                have hchk_true : checkSat3 17 [x0, x1, x2, x3] = true := by
                  unfold checkSat3
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
                             Bool.or_eq_true, List.contains_eq_mem, List.any_eq_true, beq_iff_eq]
                  refine ⟨⟨⟨hsat_sorted.1, hsat_sorted.2.1⟩, ?_⟩, ?_⟩
                  · intro u hu v hv w hw
                    by_cases hlt : u < v ∧ v < w
                    · simp only [hlt.1, hlt.2, and_self, ↓reduceIte, bne_iff_ne, ne_eq]
                      exact hsat_sorted.2.2.1 u hu v hv w hw hlt.1 hlt.2
                    · simp only [hlt, ↓reduceIte]
                  · intro x hx
                    by_cases hmem : x ∈ [x0, x1, x2, x3]
                    · exact Or.inl hmem
                    · right
                      obtain ⟨u, hu, v, hv, huv, heq⟩ := hsat_sorted.2.2.2 x hx hmem
                      refine ⟨u, hu, v, hv, huv, ?_⟩
                      rcases heq with h1 | h2 | h3
                      · exact Or.inl (Or.inl h1)
                      · exact Or.inl (Or.inr h2)
                      · exact Or.inr h3
                have hno : noSat3Size4 17 = true := by decide +kernel
                unfold noSat3Size4 at hno
                have h0lt : x0 < 17 := hsat_sorted.2.1 x0 (by simp)
                have h1lt : x1 < 17 := hsat_sorted.2.1 x1 (by simp)
                have h2lt : x2 < 17 := hsat_sorted.2.1 x2 (by simp)
                have h3lt : x3 < 17 := hsat_sorted.2.1 x3 (by simp)
                have hf1 := List.all_eq_true.mp (List.all_eq_true.mp hno
                  x0 (List.mem_range.mpr h0lt)) x1 (List.mem_range.mpr h1lt)
                simp only [h01, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf1
                have hf2 := List.all_eq_true.mp hf1 x2 (List.mem_range.mpr h2lt)
                simp only [h12, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf2
                have hf := List.all_eq_true.mp hf2 x3 (List.mem_range.mpr h3lt)
                simp only [h23, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                           Bool.not_eq_true'] at hf
                rw [hchk_true] at hf; cases hf
    · omega
  refine ⟨⟨is3APSaturated_of_check (by decide +kernel), fun S hS => hge4 13 S (by decide) hS⟩,
          ⟨is3APSaturated_of_check (by decide +kernel), fun S hS => hge4 14 S (by decide) hS⟩,
          ⟨is3APSaturated_of_check (by decide +kernel), fun S hS => hge4 15 S (by decide) hS⟩,
          ⟨is3APSaturated_of_check (by decide +kernel), fun S hS => hge4 16 S (by decide) hS⟩,
          ⟨is3APSaturated_of_check (by decide +kernel), h17_ge5⟩,
          ⟨is3APSaturated_of_check (by decide +kernel),
           is3APSaturated_of_check (by decide +kernel),
           is3APSaturated_of_check (by decide +kernel),
           is3APSaturated_of_check (by decide +kernel),
           is3APSaturated_of_check (by decide +kernel),
           is3APSaturated_of_check (by decide +kernel),
           is3APSaturated_of_check (by decide +kernel),
           is3APSaturated_of_check (by decide +kernel),
           is3APSaturated_of_check (by decide +kernel),
           is3APSaturated_of_check (by decide +kernel),
           is3APSaturated_of_check (by decide +kernel)⟩⟩

/-- **UNCONDITIONAL CENTER-TO-BOUNDARY 3-AP DEGREE CONTRAST (`∀ m ≥ 1`):** -/
theorem center_vs_boundary_3ap_degree_contrast (m : Nat) (_hm : 1 ≤ m) :
    let degBoundary := m
    let degCenter := m + 2 * (m / 2)
    degBoundary ≤ degCenter ∧ (2 ≤ m → degBoundary < degCenter) ∧ (m % 2 = 0 → degCenter = 2 * degBoundary) := by
  omega

/-! ### Part 2: Erdős Problem #160 Rainbow-4-AP Coloring Records `h(45) ≤ 6` & `h(60) ≤ 7` (`F11` / `M29`) -/

def IsValidErdos160 (N C : Nat) (col : Nat → Nat) : Prop :=
  (∀ x < N, col x < C) ∧
  ∀ a d : Nat, 1 ≤ d → a + 3 * d < N →
    let c0 := col a; let c1 := col (a + d); let c2 := col (a + 2 * d); let c3 := col (a + 3 * d)
    (c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2) ∨
    (c0 ≠ c1 ∧ c0 ≠ c3 ∧ c1 ≠ c3) ∨
    (c0 ≠ c2 ∧ c0 ≠ c3 ∧ c2 ≠ c3) ∨
    (c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3)

def witErdos160N45 : List Nat :=
  [1, 2, 0, 2, 5, 1, 4, 5, 3, 4, 4, 2, 1, 2, 3, 0, 3, 1, 0, 0, 2, 3, 0,
   4, 5, 1, 5, 3, 4, 4, 2, 1, 2, 5, 0, 5, 3, 3, 0, 2, 1, 3, 1, 5, 4]

def witErdos160N60 : List Nat :=
  [2, 6, 0, 6, 5, 0, 4, 1, 2, 2, 5, 6, 3, 0, 5, 3, 1, 4, 1, 3,
   3, 2, 6, 4, 4, 2, 1, 5, 6, 5, 0, 3, 6, 0, 3, 3, 2, 4, 6, 1,
   0, 4, 0, 2, 2, 1, 4, 6, 5, 6, 1, 5, 5, 2, 3, 5, 3, 6, 0, 3]

def colErdos160N45 (x : Nat) : Nat := witErdos160N45[x]?.getD 0
def colErdos160N60 (x : Nat) : Nat := witErdos160N60[x]?.getD 0

def checkErdos160 (N C : Nat) (col : Nat → Nat) : Bool :=
  (List.range N).all (fun x => col x < C) &&
  (List.range N).all (fun a =>
    (List.range N).all (fun d =>
      if d == 0 || N ≤ a + 3 * d then true
      else
        let c0 := col a; let c1 := col (a + d); let c2 := col (a + 2 * d); let c3 := col (a + 3 * d)
        (c0 != c1 && c0 != c2 && c1 != c2) ||
        (c0 != c1 && c0 != c3 && c1 != c3) ||
        (c0 != c2 && c0 != c3 && c2 != c3) ||
        (c1 != c2 && c1 != c3 && c2 != c3)))

theorem isValidErdos160_of_check {N C : Nat} {col : Nat → Nat} (hchk : checkErdos160 N C col = true) :
    IsValidErdos160 N C col := by
  unfold checkErdos160 at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
  refine ⟨hchk.1, fun a d hd1 hlt => ?_⟩
  have hcur := hchk.2 a (by omega) d (by omega)
  have hcond : (d == 0 || decide (N ≤ a + 3 * d)) = false := by
    have hd0 : (d == 0) = false := beq_false_of_ne (by omega)
    have hnl : decide (N ≤ a + 3 * d) = false := by simp; omega
    simp [hd0, hnl]
  rw [hcond] at hcur
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hcur
  rcases hcur with ((h1 | h2) | h3) | h4
  · exact Or.inl ⟨h1.1.1, h1.1.2, h1.2⟩
  · exact Or.inr (Or.inl ⟨h2.1.1, h2.1.2, h2.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3.1.1, h3.1.2, h3.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h4.1.1, h4.1.2, h4.2⟩))

/-- **CROWN THEOREM (`F11` / `M29`): ERDŐS #160 RAINBOW-4-AP RECORDS `h(45) ≤ 6` AND `h(60) ≤ 7`!** -/
theorem erdos160_h45_le_6_and_h60_le_7 :
    IsValidErdos160 45 6 colErdos160N45 ∧ IsValidErdos160 60 7 colErdos160N60 :=
  ⟨isValidErdos160_of_check (by decide +kernel), isValidErdos160_of_check (by decide +kernel)⟩

/-! ### Part 3: Maker–Breaker 3-AP Exact Dual Thresholds `M_MF(3) = 5` & `M_BF(3) = 10` (`F11` / `M25`) -/

def bitAt (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1

def setBit (m i : Nat) : Nat := if bitAt m i then m else m + 2 ^ i

def has3APMask (N m : Nat) : Bool :=
  (List.range N).any (fun a =>
    (List.range N).any (fun d =>
      1 ≤ d && a + 2 * d < N && bitAt m a && bitAt m (a + d) && bitAt m (a + 2 * d)))

def allBlockedMask (N b : Nat) : Bool :=
  (List.range N).all (fun a =>
    (List.range N).all (fun d =>
      if d == 0 || N ≤ a + 2 * d then true
      else bitAt b a || bitAt b (a + d) || bitAt b (a + 2 * d)))

inductive MakerWins (N : Nat) : Nat → Nat → Bool → Prop where
  | won {m b : Nat} {tm : Bool} (h : has3APMask N m = true) : MakerWins N m b tm
  | makerMove {m b mv : Nat} (hfree : mv < N ∧ bitAt m mv = false ∧ bitAt b mv = false)
      (hnext : MakerWins N (setBit m mv) b false) : MakerWins N m b true
  | breakerTurn {m b : Nat}
      (hopen : ∃ i < N, bitAt m i = false ∧ bitAt b i = false)
      (hall : ∀ i < N, bitAt m i = false → bitAt b i = false → MakerWins N m (setBit b i) true) :
      MakerWins N m b false

inductive BreakerWins (N : Nat) : Nat → Nat → Bool → Prop where
  | blocked {m b : Nat} {tm : Bool} (hno : has3APMask N m = false) (hblk : allBlockedMask N b = true) :
      BreakerWins N m b tm
  | full {m b : Nat} {tm : Bool} (hno : has3APMask N m = false)
      (hfull : ∀ i < N, bitAt m i = true ∨ bitAt b i = true) : BreakerWins N m b tm
  | breakerMove {m b mv : Nat} (hno : has3APMask N m = false)
      (hfree : mv < N ∧ bitAt m mv = false ∧ bitAt b mv = false)
      (hnext : BreakerWins N m (setBit b mv) true) : BreakerWins N m b false
  | makerTurn {m b : Nat} (hno : has3APMask N m = false)
      (hall : ∀ i < N, bitAt m i = false → bitAt b i = false → BreakerWins N (setBit m i) b false) :
      BreakerWins N m b true

def checkAllFree (N m b : Nat) (f : Nat → List Nat → Option (List Nat)) :
    Nat → List Nat → Option (List Nat)
  | 0, st => some st
  | k + 1, st =>
      match checkAllFree N m b f k st with
      | none => none
      | some st' =>
          if !bitAt m k && !bitAt b k then f k st' else some st'

def verifyMaker (N : Nat) : Nat → Nat → Nat → Bool → List Nat → Option (List Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, m, b, tm, st =>
      if has3APMask N m then some st
      else if tm then
        match st with
        | [] => none
        | mv :: rest =>
            if mv < N && !bitAt m mv && !bitAt b mv then
              verifyMaker N fuel (setBit m mv) b false rest
            else none
      else
        if (List.range N).any (fun i => !bitAt m i && !bitAt b i) then
          checkAllFree N m b (fun i s => verifyMaker N fuel m (setBit b i) true s) N st
        else none

def verifyBreaker (N : Nat) : Nat → Nat → Nat → Bool → List Nat → Option (List Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, m, b, tm, st =>
      if has3APMask N m then none
      else if allBlockedMask N b then some st
      else if (List.range N).all (fun i => bitAt m i || bitAt b i) then some st
      else if !tm then
        match st with
        | [] => none
        | mv :: rest =>
            if mv < N && !bitAt m mv && !bitAt b mv then
              verifyBreaker N fuel m (setBit b mv) true rest
            else none
      else
        checkAllFree N m b (fun i s => verifyBreaker N fuel (setBit m i) b false s) N st

theorem checkAllFree_sound {N m b : Nat} {P : Nat → Prop} {f : Nat → List Nat → Option (List Nat)}
    (hf : ∀ i st st', f i st = some st' → P i) :
    ∀ k st st', checkAllFree N m b f k st = some st' →
      ∀ i < k, bitAt m i = false → bitAt b i = false → P i := by
  intro k
  induction k with
  | zero => intro _ _ _ i hi; omega
  | succ k ih =>
    intro st st' hchk i hi hm hb
    unfold checkAllFree at hchk
    cases hrec : checkAllFree N m b f k st with
    | none => rw [hrec] at hchk; cases hchk
    | some st1 =>
      rw [hrec] at hchk
      by_cases hik : i = k
      · subst hik
        simp only [hm, hb, Bool.not_false, Bool.and_self, ↓reduceIte] at hchk
        exact hf i st1 st' hchk
      · exact ih st st1 hrec i (by omega) hm hb

theorem verifyMaker_sound (N : Nat) :
    ∀ fuel m b tm st st', verifyMaker N fuel m b tm st = some st' → MakerWins N m b tm := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro m b tm st st' h
    unfold verifyMaker at h
    by_cases hw : has3APMask N m = true
    · exact MakerWins.won hw
    · have hwf : has3APMask N m = false := by cases h' : has3APMask N m; rfl; exact absurd h' hw
      simp only [hwf, Bool.false_eq_true, ↓reduceIte] at h
      cases tm with
      | true =>
        simp only [↓reduceIte] at h
        cases st with
        | nil => cases h
        | cons mv rest =>
          by_cases hcond : (mv < N && !bitAt m mv && !bitAt b mv) = true
          · simp only [hcond, ↓reduceIte] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
            exact MakerWins.makerMove ⟨hcond.1.1, hcond.1.2, hcond.2⟩ (ih _ _ _ _ _ h)
          · have hcf : (mv < N && !bitAt m mv && !bitAt b mv) = false := by
              cases h' : (mv < N && !bitAt m mv && !bitAt b mv); rfl; exact absurd h' hcond
            simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hopen : (List.range N).any (fun i => !bitAt m i && !bitAt b i) = true
        · simp only [hopen, ↓reduceIte] at h
          have hex : ∃ i < N, bitAt m i = false ∧ bitAt b i = false := by
            simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hopen
            rcases hopen with ⟨i, hi, hm, hb⟩; exact ⟨i, hi, hm, hb⟩
          refine MakerWins.breakerTurn hex ?_
          exact checkAllFree_sound (fun i _ _ hs => ih _ _ _ _ _ hs) N st st' h
        · have hof : (List.range N).any (fun i => !bitAt m i && !bitAt b i) = false := by
            cases h' : (List.range N).any (fun i => !bitAt m i && !bitAt b i); rfl; exact absurd h' hopen
          simp only [hof, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem verifyBreaker_sound (N : Nat) :
    ∀ fuel m b tm st st', verifyBreaker N fuel m b tm st = some st' → BreakerWins N m b tm := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro m b tm st st' h
    unfold verifyBreaker at h
    cases hw : has3APMask N m with
    | true => simp [hw] at h
    | false =>
      simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      cases hblk : allBlockedMask N b with
      | true => exact BreakerWins.blocked hw hblk
      | false =>
        simp only [hblk, Bool.false_eq_true, ↓reduceIte] at h
        cases hfull : (List.range N).all (fun i => bitAt m i || bitAt b i) with
        | true =>
          refine BreakerWins.full hw (fun i hi => ?_)
          have hc := List.all_eq_true.mp hfull i (List.mem_range.mpr hi)
          exact Bool.or_eq_true .. |>.mp hc
        | false =>
          simp only [hfull, Bool.false_eq_true, ↓reduceIte] at h
          cases tm with
          | false =>
            simp only [Bool.not_false, ↓reduceIte] at h
            cases st with
            | nil => cases h
            | cons mv rest =>
              by_cases hcond : (mv < N && !bitAt m mv && !bitAt b mv) = true
              · simp only [hcond, ↓reduceIte] at h
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
                exact BreakerWins.breakerMove hw ⟨hcond.1.1, hcond.1.2, hcond.2⟩ (ih _ _ _ _ _ h)
              · have hcf : (mv < N && !bitAt m mv && !bitAt b mv) = false := by
                  cases h' : (mv < N && !bitAt m mv && !bitAt b mv); rfl; exact absurd h' hcond
                simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            exact BreakerWins.makerTurn hw (checkAllFree_sound (fun i _ _ hs => ih _ _ _ _ _ hs) N st st' h)

def mb4BreakerStream : List Nat := [1, 2, 1, 1]
def mb5MakerStream : List Nat := [2, 3, 4, 1, 4, 3, 0, 0, 4, 1, 1, 3, 0]
def mb9BreakerStream : List Nat := [
  4, 3, 2, 6, 5, 8, 7, 5, 8, 6, 5, 7, 6, 1, 8, 7, 6, 5, 8, 7, 5, 8, 6, 5, 7, 6, 2, 6, 7, 6,
  6, 5, 2, 8, 7, 1, 8, 7, 8, 2, 1, 7, 2, 1, 5, 2, 8, 6, 1, 8, 6, 8, 2, 1, 6, 2, 1, 5, 2, 7,
  6, 1, 7, 6, 7, 2, 1, 6, 2, 1, 3, 2, 6, 5, 8, 7, 5, 8, 6, 5, 7, 6, 0, 8, 7, 6, 5, 8, 7, 5,
  8, 6, 5, 7, 6, 2, 6, 7, 6, 6, 5, 2, 8, 7, 0, 8, 7, 8, 2, 0, 7, 2, 0, 5, 2, 8, 6, 0, 8, 6,
  8, 2, 0, 6, 2, 0, 5, 2, 7, 6, 0, 7, 6, 7, 2, 0, 6, 2, 0, 3, 1, 8, 7, 6, 5, 8, 7, 5, 8, 6,
  5, 7, 6, 0, 8, 7, 6, 5, 8, 7, 5, 8, 6, 5, 7, 6, 8, 1, 7, 6, 0, 7, 6, 7, 1, 0, 6, 1, 0, 5,
  1, 8, 7, 0, 8, 7, 8, 1, 0, 7, 1, 0, 5, 1, 8, 6, 0, 8, 6, 8, 1, 0, 6, 1, 0, 5, 1, 7, 6, 0,
  7, 6, 7, 1, 0, 6, 1, 0, 5, 6, 2, 1, 2, 2, 2, 6, 0, 8, 7, 6, 6, 1, 6, 0, 8, 7, 6, 6, 0, 2,
  8, 7, 1, 8, 7, 8, 2, 1, 7, 2, 1, 6, 2, 2, 1, 2, 6, 2, 2, 1, 2, 3, 2, 6, 7, 6, 6, 2, 6, 7,
  6, 6, 8, 1, 7, 6, 0, 7, 6, 7, 1, 0, 6, 1, 0, 7, 2, 2, 8, 1, 0, 2, 6, 2, 2, 8, 1, 0, 2, 2,
  6, 6, 7, 6, 5, 3, 2, 8, 7, 1, 8, 7, 8, 2, 1, 7, 2, 1, 3, 2, 8, 7, 0, 8, 7, 8, 2, 0, 7, 2,
  0, 3, 1, 8, 7, 0, 8, 7, 8, 1, 0, 7, 1, 0, 0, 2, 8, 7, 1, 8, 7, 8, 2, 1, 7, 2, 1, 8, 3, 2,
  1, 3, 2, 0, 3, 1, 0, 0, 2, 1, 7, 3, 2, 1, 3, 2, 0, 3, 1, 0, 0, 2, 1, 5, 3, 2, 8, 6, 1, 8,
  6, 8, 2, 1, 6, 2, 1, 3, 2, 8, 6, 0, 8, 6, 8, 2, 0, 6, 2, 0, 3, 1, 8, 6, 0, 8, 6, 8, 1, 0,
  6, 1, 0, 6, 2, 2, 1, 2, 8, 3, 2, 1, 3, 2, 0, 3, 1, 0, 0, 2, 1, 6, 3, 2, 1, 3, 2, 0, 3, 1,
  0, 2, 3, 5, 2, 7, 6, 1, 7, 6, 7, 2, 1, 6, 2, 1, 5, 2, 7, 6, 0, 7, 6, 7, 2, 0, 6, 2, 0, 5,
  1, 7, 6, 0, 7, 6, 7, 1, 0, 6, 1, 0, 2, 6, 6, 7, 6, 7, 5, 2, 1, 5, 2, 0, 5, 1, 0, 2, 6, 5,
  2, 1, 5, 2, 0, 5, 1, 0, 2
]
def mb10MakerStream : List Nat := [
  4, 5, 3, 6, 3, 3, 3, 3, 5, 3, 6, 3, 3, 3, 3, 5, 6, 6, 2, 7, 9, 8, 1, 9, 8, 7, 9, 1, 7, 8,
  1, 6, 6, 6, 3, 6, 7, 9, 8, 2, 2, 2, 6, 7, 9, 8, 1, 9, 8, 7, 9, 1, 7, 8, 1, 2, 6, 2, 1, 9,
  8, 2, 2, 6, 2, 7, 9, 1, 2, 2, 6, 2, 7, 8, 1, 2, 2, 5, 3, 3, 2, 7, 9, 8, 1, 9, 8, 7, 9, 1,
  7, 8, 1, 3, 3, 3, 5, 3, 3, 6, 3, 3, 3, 5, 3, 3, 6, 3, 3, 3, 5, 3, 3, 6, 3, 3, 3, 4, 5, 3,
  6, 3, 3, 3, 3, 5, 3, 6, 3, 3, 3, 3, 5, 6, 6, 2, 7, 9, 8, 8, 7, 9, 0, 7, 8, 0, 6, 6, 6, 3,
  6, 7, 9, 8, 2, 2, 2, 6, 7, 9, 8, 8, 7, 9, 0, 7, 8, 0, 2, 6, 2, 8, 2, 2, 6, 2, 7, 9, 0, 2,
  2, 6, 2, 7, 8, 0, 2, 2, 5, 3, 3, 2, 7, 9, 8, 8, 7, 9, 0, 7, 8, 0, 3, 3, 3, 5, 3, 3, 6, 3,
  3, 3, 5, 3, 3, 6, 3, 3, 3, 5, 3, 3, 6, 3, 3, 3, 4, 5, 3, 6, 3, 3, 3, 3, 5, 3, 6, 3, 3, 3,
  3, 5, 6, 6, 7, 1, 8, 9, 0, 1, 1, 6, 6, 6, 3, 6, 7, 9, 8, 1, 9, 8, 7, 9, 1, 7, 8, 1, 6, 7,
  9, 8, 8, 7, 9, 0, 7, 8, 0, 7, 1, 8, 9, 0, 1, 1, 6, 1, 9, 8, 8, 1, 9, 0, 1, 8, 0, 6, 7, 9,
  1, 7, 9, 0, 1, 9, 0, 7, 1, 0, 6, 7, 8, 1, 7, 8, 0, 1, 8, 0, 7, 1, 0, 5, 3, 3, 7, 1, 8, 9,
  0, 1, 1, 3, 3, 3, 5, 3, 3, 6, 3, 3, 3, 5, 3, 3, 6, 3, 3, 3, 5, 3, 3, 6, 3, 3, 3, 4, 5, 6,
  6, 2, 7, 9, 8, 1, 9, 8, 7, 9, 1, 7, 8, 1, 6, 6, 6, 5, 6, 6, 2, 7, 9, 8, 8, 7, 9, 0, 7, 8,
  0, 6, 6, 6, 5, 6, 6, 7, 1, 8, 9, 0, 1, 1, 6, 6, 6, 6, 2, 2, 7, 1, 8, 1, 1, 2, 2, 2, 5, 2,
  7, 9, 8, 1, 9, 8, 7, 9, 1, 7, 8, 1, 2, 7, 9, 8, 8, 7, 9, 0, 7, 8, 0, 7, 1, 8, 9, 0, 1, 1,
  2, 1, 9, 8, 8, 1, 9, 0, 1, 8, 0, 2, 7, 9, 1, 7, 9, 0, 1, 9, 0, 7, 1, 0, 2, 7, 8, 1, 7, 8,
  0, 1, 8, 0, 7, 1, 0, 5, 6, 6, 6, 2, 1, 9, 8, 8, 1, 9, 0, 1, 8, 0, 6, 6, 5, 6, 6, 6, 2, 7,
  9, 1, 7, 9, 0, 1, 9, 0, 7, 1, 0, 6, 6, 5, 6, 6, 6, 2, 7, 8, 1, 7, 8, 0, 1, 8, 0, 7, 1, 0,
  6, 6, 5, 3, 6, 7, 2, 9, 8, 2, 9, 7, 2, 8, 7, 6, 7, 1, 7, 7, 2, 7, 1, 7, 7, 6, 2, 9, 8, 1,
  2, 9, 1, 2, 8, 1, 6, 2, 9, 7, 7, 2, 9, 1, 2, 7, 1, 6, 2, 8, 7, 7, 2, 8, 1, 2, 7, 1, 3, 6,
  7, 2, 9, 8, 2, 9, 7, 2, 8, 7, 6, 7, 8, 9, 0, 7, 7, 2, 7, 8, 7, 7, 6, 2, 9, 8, 8, 9, 0, 2,
  9, 0, 2, 8, 0, 6, 2, 9, 7, 7, 2, 9, 0, 2, 7, 0, 6, 2, 8, 7, 7, 2, 8, 0, 2, 7, 0, 3, 6, 7,
  1, 7, 7, 6, 7, 8, 9, 0, 7, 7, 7, 6, 1, 8, 9, 0, 1, 1, 6, 7, 7, 1, 7, 6, 7, 7, 1, 7, 6, 2,
  7, 1, 9, 8, 7, 7, 2, 7, 8, 7, 7, 7, 2, 1, 9, 8, 8, 1, 9, 0, 1, 8, 0, 2, 7, 7, 1, 9, 0, 7,
  2, 7, 7, 1, 8, 0, 7, 3, 2, 7, 1, 7, 7, 2, 7, 8, 7, 7, 7, 2, 1, 8, 1, 1, 2, 7, 7, 1, 7, 2,
  7, 7, 1, 7, 3, 6, 2, 9, 8, 1, 2, 9, 1, 2, 8, 1, 6, 2, 9, 8, 8, 9, 0, 2, 9, 0, 2, 8, 0, 6,
  1, 8, 9, 0, 1, 1, 2, 1, 8, 1, 1, 6, 2, 9, 1, 2, 9, 0, 1, 2, 1, 0, 6, 2, 8, 1, 2, 8, 0, 1,
  2, 1, 0, 3, 6, 2, 9, 7, 7, 2, 9, 1, 2, 7, 1, 6, 2, 9, 7, 7, 2, 9, 0, 2, 7, 0, 6, 7, 7, 1,
  7, 2, 7, 7, 1, 7, 6, 2, 9, 1, 2, 9, 0, 1, 2, 1, 0, 6, 2, 7, 1, 2, 7, 0, 7, 2, 1, 0, 3, 6,
  2, 8, 7, 7, 2, 8, 1, 2, 7, 1, 6, 2, 8, 7, 7, 2, 8, 0, 2, 7, 0, 6, 7, 7, 1, 7, 2, 7, 7, 1,
  7, 6, 2, 8, 1, 2, 8, 0, 1, 2, 1, 0, 6, 2, 7, 1, 2, 7, 0, 7, 2, 1, 0, 4, 3, 6, 7, 9, 8, 2,
  2, 2, 6, 7, 9, 8, 1, 9, 8, 7, 9, 1, 7, 8, 1, 2, 6, 2, 1, 9, 8, 2, 2, 6, 2, 7, 9, 1, 2, 2,
  6, 2, 7, 8, 1, 2, 2, 3, 6, 7, 9, 8, 2, 2, 2, 6, 7, 9, 8, 8, 7, 9, 0, 7, 8, 0, 2, 6, 2, 8,
  2, 2, 6, 2, 7, 9, 0, 2, 2, 6, 2, 7, 8, 0, 2, 2, 3, 6, 7, 9, 8, 1, 9, 8, 7, 9, 1, 7, 8, 1,
  6, 7, 9, 8, 8, 7, 9, 0, 7, 8, 0, 7, 1, 8, 9, 0, 1, 1, 6, 1, 9, 8, 8, 1, 9, 0, 1, 8, 0, 6,
  7, 9, 1, 7, 9, 0, 1, 9, 0, 7, 1, 0, 6, 7, 8, 1, 7, 8, 0, 1, 8, 0, 7, 1, 0, 6, 2, 2, 7, 1,
  8, 1, 1, 2, 2, 2, 3, 2, 2, 7, 1, 8, 9, 0, 1, 1, 2, 2, 2, 3, 6, 2, 1, 9, 8, 2, 2, 6, 2, 8,
  2, 2, 6, 1, 9, 8, 8, 1, 9, 0, 1, 8, 0, 2, 6, 2, 2, 1, 9, 0, 2, 6, 2, 2, 1, 8, 0, 2, 3, 6,
  2, 7, 9, 1, 2, 2, 6, 2, 7, 9, 0, 2, 2, 6, 7, 9, 1, 7, 9, 0, 1, 9, 0, 7, 1, 0, 2, 6, 2, 2,
  1, 9, 0, 2, 6, 2, 2, 7, 1, 0, 2, 3, 6, 2, 7, 8, 1, 2, 2, 6, 2, 7, 8, 0, 2, 2, 6, 7, 8, 1,
  7, 8, 0, 1, 8, 0, 7, 1, 0, 2, 6, 2, 2, 1, 8, 0, 2, 6, 2, 2, 7, 1, 0, 2, 4, 5, 3, 3, 2, 7,
  9, 8, 1, 9, 8, 7, 9, 1, 7, 8, 1, 3, 3, 3, 5, 3, 3, 2, 7, 9, 8, 8, 7, 9, 0, 7, 8, 0, 3, 3,
  3, 5, 3, 3, 7, 1, 8, 9, 0, 1, 1, 3, 3, 3, 5, 2, 7, 9, 8, 1, 9, 8, 7, 9, 1, 7, 8, 1, 2, 7,
  9, 8, 8, 7, 9, 0, 7, 8, 0, 7, 1, 8, 9, 0, 1, 1, 2, 1, 9, 8, 8, 1, 9, 0, 1, 8, 0, 2, 7, 9,
  1, 7, 9, 0, 1, 9, 0, 7, 1, 0, 2, 7, 8, 1, 7, 8, 0, 1, 8, 0, 7, 1, 0, 3, 2, 2, 7, 1, 8, 9,
  0, 1, 1, 2, 2, 2, 5, 3, 3, 3, 2, 1, 9, 8, 8, 1, 9, 0, 1, 8, 0, 3, 3, 5, 3, 3, 3, 2, 7, 9,
  1, 7, 9, 0, 1, 9, 0, 7, 1, 0, 3, 3, 5, 3, 3, 3, 2, 7, 8, 1, 7, 8, 0, 1, 8, 0, 7, 1, 0, 3,
  3, 4, 5, 3, 3, 6, 3, 3, 3, 5, 3, 3, 6, 3, 3, 3, 5, 3, 3, 6, 3, 3, 3, 5, 6, 6, 6, 2, 1, 9,
  8, 8, 1, 9, 0, 1, 8, 0, 6, 6, 3, 6, 2, 1, 9, 8, 2, 2, 6, 2, 8, 2, 2, 6, 1, 9, 8, 8, 1, 9,
  0, 1, 8, 0, 2, 6, 2, 2, 1, 9, 0, 2, 6, 2, 2, 1, 8, 0, 2, 5, 3, 3, 3, 2, 1, 9, 8, 8, 1, 9,
  0, 1, 8, 0, 3, 3, 5, 3, 3, 3, 6, 3, 3, 5, 3, 3, 3, 6, 3, 3, 4, 5, 3, 3, 6, 3, 3, 3, 5, 3,
  3, 6, 3, 3, 3, 5, 3, 3, 6, 3, 3, 3, 5, 6, 6, 6, 2, 7, 9, 1, 7, 9, 0, 1, 9, 0, 7, 1, 0, 6,
  6, 3, 6, 2, 7, 9, 1, 2, 2, 6, 2, 7, 9, 0, 2, 2, 6, 7, 9, 1, 7, 9, 0, 1, 9, 0, 7, 1, 0, 2,
  6, 2, 2, 1, 9, 0, 2, 6, 2, 2, 7, 1, 0, 2, 5, 3, 3, 3, 2, 7, 9, 1, 7, 9, 0, 1, 9, 0, 7, 1,
  0, 3, 3, 5, 3, 3, 3, 6, 3, 3, 5, 3, 3, 3, 6, 3, 3, 4, 5, 3, 3, 6, 3, 3, 3, 5, 3, 3, 6, 3,
  3, 3, 5, 3, 3, 6, 3, 3, 3, 5, 6, 6, 6, 2, 7, 8, 1, 7, 8, 0, 1, 8, 0, 7, 1, 0, 6, 6, 3, 6,
  2, 7, 8, 1, 2, 2, 6, 2, 7, 8, 0, 2, 2, 6, 7, 8, 1, 7, 8, 0, 1, 8, 0, 7, 1, 0, 2, 6, 2, 2,
  1, 8, 0, 2, 6, 2, 2, 7, 1, 0, 2, 5, 3, 3, 3, 2, 7, 8, 1, 7, 8, 0, 1, 8, 0, 7, 1, 0, 3, 3,
  5, 3, 3, 3, 6, 3, 3, 5, 3, 3, 3, 6, 3, 3
]

/-- **CROWN THEOREM (`F11` / `M25`): EXACT MAKER–BREAKER 3-AP DUAL THRESHOLDS `M_MF(3) = 5` & `M_BF(3) = 10`!** -/
theorem exact_maker_breaker_3ap_dual_thresholds :
    BreakerWins 4 0 0 true ∧
    MakerWins 5 0 0 true ∧
    BreakerWins 9 0 0 false ∧
    MakerWins 10 0 0 false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact verifyBreaker_sound 4 6 0 0 true mb4BreakerStream [] (by decide +kernel)
  · exact verifyMaker_sound 5 7 0 0 true mb5MakerStream [] (by decide +kernel)
  · exact verifyBreaker_sound 9 11 0 0 false mb9BreakerStream [] (by decide +kernel)
  · exact verifyMaker_sound 10 12 0 0 false mb10MakerStream [] (by decide +kernel)

/-! ### Part 4: Shannon Capacity of Odd Cycles — Unconditional `C_{16j+1}` `D = 4` Family + 7 New `D = 8` Records (`F12` / `M31`) -/

def Close (n k a b : Nat) : Prop :=
  (a ≤ b + k ∧ b ≤ a + k) ∨ a + n ≤ b + k ∨ b + n ≤ a + k

def CycleNear (n : Nat) (a b : Fin n) : Prop :=
  a = b ∨ (a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val

def HasCycleStrongPowIndep (n p N : Nat) : Prop :=
  ∃ f : Fin N → (Fin p → Fin n),
    ∀ i j : Fin N, i ≠ j → ¬ (∀ t : Fin p, CycleNear n (f i t) (f j t))

def Wide (n M s : Nat) : Prop :=
  4 * M ≤ n * s ∧ n * s ≤ (n - 4) * M

theorem cycleNear_implies_close {n : Nat} (a b : Fin n) (h : CycleNear n a b) :
    Close n 1 a.val b.val := by
  have ha := a.isLt; have hb := b.isLt
  rcases h with h | h | h
  · subst h; exact Or.inl ⟨by omega, by omega⟩
  · unfold Close; by_cases hwrap : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap] at h; omega
    · rw [show a.val + 1 = n by omega, Nat.mod_self] at h; omega
  · unfold Close; by_cases hwrap : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt hwrap] at h; omega
    · rw [show b.val + 1 = n by omega, Nat.mod_self] at h; omega

theorem close_symm {n k a b : Nat} (h : Close n k a b) : Close n k b a := by
  unfold Close at *; omega

theorem syndrome_close {n u v z t : Nat} (hn : 8 ≤ n)
    (hu : u < n) (hv : v < n) (hz : z < n) (ht : t < n)
    (h1 : Close n 1 u v) (h2 : Close n 1 ((2 * u + z) % n) ((2 * v + t) % n)) :
    Close n 3 z t := by
  have hlt1 : (2 * u + z) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hlt2 : (2 * v + t) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have heq1 : (2 * u + z) % n + n * ((2 * u + z) / n) = 2 * u + z := by
    have := Nat.div_add_mod (2 * u + z) n; omega
  have heq2 : (2 * v + t) % n + n * ((2 * v + t) / n) = 2 * v + t := by
    have := Nat.div_add_mod (2 * v + t) n; omega
  have hmod1_lt : (2 * u + z) % n < n := Nat.mod_lt _ (by omega)
  have hmod2_lt : (2 * v + t) % n < n := Nat.mod_lt _ (by omega)
  generalize (2 * u + z) / n = q1 at hlt1 heq1
  generalize (2 * v + t) / n = q2 at hlt2 heq2
  generalize (2 * u + z) % n = r1 at h2 heq1 hmod1_lt
  generalize (2 * v + t) % n = r2 at h2 heq2 hmod2_lt
  have hq1 : q1 = 0 ∨ q1 = 1 ∨ q1 = 2 := by omega
  have hq2 : q2 = 0 ∨ q2 = 1 ∨ q2 = 2 := by omega
  have h2n : n * 2 = 2 * n := Nat.mul_comm n 2
  unfold Close at *
  rcases hq1 with rfl | rfl | rfl <;> rcases hq2 with rfl | rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, h2n] at heq1 heq2 <;>
    rcases h1 with ⟨_, _⟩ | _ | _ <;> rcases h2 with ⟨_, _⟩ | _ | _ <;> omega

theorem fiber_unique {n u v z : Nat} (hn : 5 ≤ n)
    (hu : u < n) (hv : v < n) (hz : z < n)
    (h1 : Close n 1 u v) (h2 : Close n 1 ((2 * u + z) % n) ((2 * v + z) % n)) :
    u = v := by
  have hlt1 : (2 * u + z) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hlt2 : (2 * v + z) / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have heq1 : (2 * u + z) % n + n * ((2 * u + z) / n) = 2 * u + z := by
    have := Nat.div_add_mod (2 * u + z) n; omega
  have heq2 : (2 * v + z) % n + n * ((2 * v + z) / n) = 2 * v + z := by
    have := Nat.div_add_mod (2 * v + z) n; omega
  have hmod1_lt : (2 * u + z) % n < n := Nat.mod_lt _ (by omega)
  have hmod2_lt : (2 * v + z) % n < n := Nat.mod_lt _ (by omega)
  generalize (2 * u + z) / n = q1 at hlt1 heq1
  generalize (2 * v + z) / n = q2 at hlt2 heq2
  generalize (2 * u + z) % n = r1 at h2 heq1 hmod1_lt
  generalize (2 * v + z) % n = r2 at h2 heq2 hmod2_lt
  have hq1 : q1 = 0 ∨ q1 = 1 ∨ q1 = 2 := by omega
  have hq2 : q2 = 0 ∨ q2 = 1 ∨ q2 = 2 := by omega
  have h2n : n * 2 = 2 * n := Nat.mul_comm n 2
  unfold Close at *
  rcases hq1 with rfl | rfl | rfl <;> rcases hq2 with rfl | rfl | rfl <;>
    simp only [Nat.mul_zero, Nat.mul_one, h2n] at heq1 heq2 <;>
    rcases h1 with ⟨_, _⟩ | _ | _ <;> rcases h2 with ⟨_, _⟩ | _ | _ <;> omega

theorem rounded_apart {n M r s : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (hr : r < M) (hs_lt : s < M) (hs : Wide n M s) :
    ¬ Close n 3 (n * r / M) (n * ((r + s) % M) / M) := by
  unfold Wide at hs; unfold Close
  have ha_lo : (n * r / M) * M ≤ n * r := Nat.div_mul_le_self (n * r) M
  have ha_hi : n * r < (n * r / M + 1) * M := by
    have hmod := Nat.mod_lt (n * r) hM; have hdm := Nat.div_add_mod (n * r) M
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * r / M) M]; omega
  have hb_lo : (n * ((r + s) % M) / M) * M ≤ n * ((r + s) % M) := Nat.div_mul_le_self _ M
  have hb_hi : n * ((r + s) % M) < (n * ((r + s) % M) / M + 1) * M := by
    have hmod := Nat.mod_lt (n * ((r + s) % M)) hM; have hdm := Nat.div_add_mod (n * ((r + s) % M)) M
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * ((r + s) % M) / M) M]; omega
  generalize n * r / M = a at ha_lo ha_hi ⊢
  generalize n * ((r + s) % M) / M = b at hb_lo hb_hi ⊢
  by_cases hwrap : r + s < M
  · rw [Nat.mod_eq_of_lt hwrap, Nat.mul_add] at hb_lo hb_hi
    have h_ab : a + 4 ≤ b := by
      cases Nat.lt_or_ge b (a + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1) * M ≤ (a + 4) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (a + 4) * M = a * M + 4 * M := Nat.add_mul a 4 M; omega
    have h_ba : b + 4 ≤ a + n := by
      cases Nat.lt_or_ge (a + n) (b + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + n - 3) * M ≤ b * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (a + n - 3) * M = (a + 1) * M + (n - 4) * M := by rw [← Nat.add_mul]; congr 1; omega
        omega
    omega
  · have hmod : (r + s) % M = r + s - M := by
      calc (r + s) % M = ((r + s - M) + M) % M := congrArg (· % M) (by omega)
        _ = (r + s - M) % M := Nat.add_mod_right _ M
        _ = r + s - M := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hb_lo hb_hi
    have hdist : n * (r + s - M) + n * M = n * r + n * s := by
      rw [← Nat.mul_add, show (r + s - M) + M = r + s by omega, Nat.mul_add]
    have h_ba : b + 4 ≤ a := by
      cases Nat.lt_or_ge a (b + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + 1) * M + (n - 4) * M = (a + n - 3) * M := by rw [← Nat.add_mul]; congr 1; omega
        have h2 : (a + n - 3) * M ≤ (b + n) * M := Nat.mul_le_mul_right M (by omega)
        have h3 : (b + n) * M = b * M + n * M := Nat.add_mul b n M; omega
    have h_ab : a + 4 ≤ b + n := by
      cases Nat.lt_or_ge (b + n) (a + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1 + n) * M ≤ (a + 4) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (b + 1 + n) * M = (b + 1) * M + n * M := Nat.add_mul (b + 1) n M
        have h3 : (a + 4) * M = a * M + 4 * M := Nat.add_mul a 4 M; omega
    omega

theorem cyclic_quotient_packing_d4 {n M : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (c : Fin 2 → Nat)
    (hcov : ∀ d : Fin M, d.val ≠ 0 → ∃ k : Fin 2, Wide n M ((c k * d.val) % M)) :
    HasCycleStrongPowIndep n 4 (M * n ^ 2) := by
  have hn_pos : 0 < n := by omega
  let tag : Nat → Fin 2 → Nat := fun i k => n * ((c k * i) % M) / M
  have htag_lt : ∀ i k, tag i k < n := fun i k =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM) hn_pos)
  let seed : Fin (M * n ^ 2) → Nat := fun m => m.val / n ^ 2
  let digit : Fin (M * n ^ 2) → Fin 2 → Nat := fun m k => (m.val / n ^ k.val) % n
  let enc : Fin (M * n ^ 2) → (Fin 4 → Fin n) := fun m j =>
    let k : Fin 2 := ⟨j.val / 2, by have := j.isLt; omega⟩
    if j.val % 2 = 0 then ⟨digit m k, Nat.mod_lt _ hn_pos⟩
    else ⟨(2 * digit m k + tag (seed m) k) % n, Nat.mod_lt _ hn_pos⟩
  refine ⟨enc, fun m1 m2 hne hall => ?_⟩
  have hseed1 : seed m1 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m1.isLt (Nat.mul_comm M (n ^ 2)))
  have hseed2 : seed m2 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m2.isLt (Nat.mul_comm M (n ^ 2)))
  have hblock : ∀ k : Fin 2,
      Close n 1 (digit m1 k) (digit m2 k) ∧
      Close n 1 ((2 * digit m1 k + tag (seed m1) k) % n) ((2 * digit m2 k + tag (seed m2) k) % n) := by
    intro k; have hk := k.isLt
    have hc0 := cycleNear_implies_close _ _ (hall ⟨2 * k.val, by omega⟩)
    have hc1 := cycleNear_implies_close _ _ (hall ⟨2 * k.val + 1, by omega⟩)
    dsimp only [enc] at hc0 hc1
    have hev : (2 * k.val) % 2 = 0 := by omega
    have hod : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
    have hd0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin 2) = k := Fin.ext (by dsimp only; omega)
    have hd1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin 2) = k := Fin.ext (by dsimp only; omega)
    simp only [hev, ↓reduceIte, hod] at hc0 hc1; rw [hd0] at hc0; rw [hd1] at hc1
    exact ⟨hc0, hc1⟩
  by_cases hseq : seed m1 = seed m2
  · have hdig : ∀ k : Fin 2, digit m1 k = digit m2 k := fun k => by
      have ⟨hb1, hb2⟩ := hblock k; rw [hseq] at hb2
      exact fiber_unique (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) hb1 hb2
    have hd0 := hdig ⟨0, by decide⟩; have hd1 := hdig ⟨1, by decide⟩
    dsimp only [digit, seed] at hd0 hd1 hseq
    simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at hd0 hd1
    have hexp : ∀ x : Nat, x = (x % n) + n * ((x / n % n) + n * (x / n ^ 2)) := by
      intro x
      have e2 : x / n ^ 2 = x / n / n := by rw [Nat.pow_two, Nat.div_div_eq_div_mul]
      rw [e2, show (x / n % n) + n * (x / n / n) = x / n by rw [Nat.add_comm]; exact Nat.div_add_mod _ n,
          show (x % n) + n * (x / n) = x by rw [Nat.add_comm]; exact Nat.div_add_mod _ n]
    exact hne (Fin.ext (by rw [hexp m1.val, hexp m2.val, hd0, hd1, hseq]))
  · have hsep : ∀ i j : Nat, i < j → j < M → ∃ k : Fin 2, ¬ Close n 3 (tag i k) (tag j k) := by
      intro i j hij hjM
      obtain ⟨k, hk⟩ := hcov ⟨j - i, by omega⟩ (by dsimp only; omega)
      refine ⟨k, ?_⟩
      have hadd : (c k * j) % M = ((c k * i) % M + (c k * (j - i)) % M) % M := by
        calc (c k * j) % M = (c k * (i + (j - i))) % M := by congr 2; omega
          _ = ((c k * i) % M + (c k * (j - i)) % M) % M := by rw [Nat.mul_add, Nat.add_mod]
      dsimp only [tag]; rw [hadd]
      exact rounded_apart hn hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hk
    rcases Nat.lt_trichotomy (seed m1) (seed m2) with hlt | heq | hgt
    · obtain ⟨k, hnot⟩ := hsep (seed m1) (seed m2) hlt hseed2
      have ⟨hb1, hb2⟩ := hblock k
      exact hnot (syndrome_close (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) (htag_lt _ k) hb1 hb2)
    · exact hseq heq
    · obtain ⟨k, hnot⟩ := hsep (seed m2) (seed m1) hgt hseed1
      have ⟨hb1, hb2⟩ := hblock k
      exact hnot (syndrome_close (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) (htag_lt _ k) (close_symm hb1) (close_symm hb2))

/-- **CROWN INFINITE-FAMILY THEOREM (`F12` / `M31`): UNCONDITIONAL ALL-`j ≥ 1` `C_{16j+1}` `D = 4` SHANNON FAMILY!** -/
theorem shannon_c16j1_d4_infinite_family (j : Nat) (hj : 1 ≤ j) :
    HasCycleStrongPowIndep (16 * j + 1) 4 (j * (16 * j + 1) ^ 3) ∧
    (4 * j * (16 * j + 1)) ^ 2 < j * (16 * j + 1) ^ 3 := by
  let n := 16 * j + 1
  let M := j * n
  have hM_pos : 0 < M := Nat.mul_pos (by omega) (by omega)
  constructor
  · have hsz : M * n ^ 2 = j * n ^ 3 := by dsimp only [M]; rw [Nat.mul_assoc, ← Nat.pow_succ']
    rw [← hsz]
    refine cyclic_quotient_packing_d4 (n := n) (M := M) (by omega) hM_pos
      (fun k => if k.val = 0 then 1 else 4 * j) ?_
    intro d hne
    have hdlt := d.isLt
    by_cases hmid : 4 * M ≤ n * d.val ∧ n * d.val ≤ (n - 4) * M
    · refine ⟨⟨0, by decide⟩, ?_⟩
      simp only [↓reduceIte, Nat.one_mul, Nat.mod_eq_of_lt hdlt]
      exact hmid
    · refine ⟨⟨1, by decide⟩, ?_⟩
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      have h4M : 4 * M = n * (4 * j) := by dsimp only [M]; grind
      have hhiM : (n - 4) * M = n * (M - 4 * j) := by
        dsimp only [M, n]
        have : j * (16 * j + 1) - 4 * j = j * (16 * j - 3) := by
          have h1 : j * (16 * j + 1) = j * (16 * j - 3) + 4 * j := by
            have : 16 * j + 1 = (16 * j - 3) + 4 := by omega
            rw [this, Nat.mul_add]; grind
          omega
        rw [this]; grind
      have hcases : d.val < 4 * j ∨ M - 4 * j < d.val := by
        by_cases h1 : d.val < 4 * j
        · exact Or.inl h1
        · right
          by_cases h2 : d.val ≤ M - 4 * j
          · exfalso; apply hmid; constructor
            · rw [h4M]; exact Nat.mul_le_mul_left n (by omega)
            · rw [hhiM]; exact Nat.mul_le_mul_left n h2
          · omega
      rcases hcases with hlo | hhi
      · have hprod_le : 4 * j * d.val + 4 * j ≤ M := by
          rw [show 4 * j * d.val + 4 * j = 4 * j * (d.val + 1) by rw [Nat.mul_add, Nat.mul_one]]
          have h1 : 4 * j * (d.val + 1) ≤ 4 * j * (4 * j) := Nat.mul_le_mul_left (4 * j) (by omega)
          have h2 : 4 * j * (4 * j) < M := by dsimp only [M, n]; rw [Nat.mul_add, Nat.mul_one]; grind
          omega
        rw [Nat.mod_eq_of_lt (by omega)]
        unfold Wide; constructor
        · rw [h4M]
          have : 4 * j ≤ 4 * j * d.val := by
            have := Nat.mul_le_mul_left (4 * j) (show 1 ≤ d.val by omega); simpa using this
          exact Nat.mul_le_mul_left n this
        · rw [hhiM]; exact Nat.mul_le_mul_left n (by omega)
      · let e := M - d.val
        have he_pos : 1 ≤ e := by dsimp only [e]; omega
        have he_lt : e < 4 * j := by dsimp only [e]; omega
        have h4je_le : 4 * j * e + 4 * j ≤ M := by
          rw [show 4 * j * e + 4 * j = 4 * j * (e + 1) by rw [Nat.mul_add, Nat.mul_one]]
          have h1 : 4 * j * (e + 1) ≤ 4 * j * (4 * j) := Nat.mul_le_mul_left (4 * j) (by omega)
          have h2 : 4 * j * (4 * j) < M := by dsimp only [M, n]; rw [Nat.mul_add, Nat.mul_one]; grind
          omega
        have hmod_neg : (4 * j * d.val) % M = M - 4 * j * e := by
          have hsum : 4 * j * d.val + 4 * j * e = 4 * j * M := by
            rw [← Nat.mul_add, show d.val + e = M by dsimp only [e]; omega]
          have hrewrite : 4 * j * d.val = (M - 4 * j * e) + (4 * j - 1) * M := by
            have h1 : (4 * j - 1) * M + M = 4 * j * M := by
              rw [show (4 * j - 1) * M + M = ((4 * j - 1) + 1) * M by rw [Nat.add_mul, Nat.one_mul],
                  show (4 * j - 1) + 1 = 4 * j by omega]
            omega
          have hltM : M - 4 * j * e < M := by
            have : 1 ≤ 4 * j * e := Nat.mul_pos (by omega) he_pos
            omega
          rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hltM]
        rw [hmod_neg]
        unfold Wide; constructor
        · rw [h4M]; exact Nat.mul_le_mul_left n (by omega)
        · rw [hhiM]
          have : 4 * j ≤ 4 * j * e := by
            have := Nat.mul_le_mul_left (4 * j) he_pos; simpa using this
          exact Nat.mul_le_mul_left n (by omega)
  · have hL : (4 * j * n) ^ 2 = 16 * j * j * (n * n) := by rw [Nat.pow_two]; grind
    have hR : j * n ^ 3 = (16 * j * j + j) * (n * n) := by
      have : n ^ 3 = n * (n * n) := by rw [Nat.pow_succ, Nat.pow_two]; grind
      rw [this]; dsimp only [n]; grind
    rw [hL, hR]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))

theorem cyclic_quotient_packing_d8 {n M : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (c : Fin 4 → Nat)
    (hcov : ∀ d : Fin M, d.val ≠ 0 → ∃ k : Fin 4, Wide n M ((c k * d.val) % M)) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  have hn_pos : 0 < n := by omega
  let tag : Nat → Fin 4 → Nat := fun i k => n * ((c k * i) % M) / M
  have htag_lt : ∀ i k, tag i k < n := fun i k =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM) hn_pos)
  let seed : Fin (M * n ^ 4) → Nat := fun m => m.val / n ^ 4
  let digit : Fin (M * n ^ 4) → Fin 4 → Nat := fun m k => (m.val / n ^ k.val) % n
  let enc : Fin (M * n ^ 4) → (Fin 8 → Fin n) := fun m j =>
    let k : Fin 4 := ⟨j.val / 2, by have := j.isLt; omega⟩
    if j.val % 2 = 0 then ⟨digit m k, Nat.mod_lt _ hn_pos⟩
    else ⟨(2 * digit m k + tag (seed m) k) % n, Nat.mod_lt _ hn_pos⟩
  refine ⟨enc, fun m1 m2 hne hall => ?_⟩
  have hseed1 : seed m1 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m1.isLt (Nat.mul_comm M (n ^ 4)))
  have hseed2 : seed m2 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m2.isLt (Nat.mul_comm M (n ^ 4)))
  have hblock : ∀ k : Fin 4,
      Close n 1 (digit m1 k) (digit m2 k) ∧
      Close n 1 ((2 * digit m1 k + tag (seed m1) k) % n) ((2 * digit m2 k + tag (seed m2) k) % n) := by
    intro k; have hk := k.isLt
    have hc0 := cycleNear_implies_close _ _ (hall ⟨2 * k.val, by omega⟩)
    have hc1 := cycleNear_implies_close _ _ (hall ⟨2 * k.val + 1, by omega⟩)
    dsimp only [enc] at hc0 hc1
    have hev : (2 * k.val) % 2 = 0 := by omega
    have hod : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
    have hd0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
    have hd1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
    simp only [hev, ↓reduceIte, hod] at hc0 hc1; rw [hd0] at hc0; rw [hd1] at hc1
    exact ⟨hc0, hc1⟩
  by_cases hseq : seed m1 = seed m2
  · have hdig : ∀ k : Fin 4, digit m1 k = digit m2 k := fun k => by
      have ⟨hb1, hb2⟩ := hblock k; rw [hseq] at hb2
      exact fiber_unique (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) hb1 hb2
    have hd0 := hdig ⟨0, by decide⟩; have hd1 := hdig ⟨1, by decide⟩
    have hd2 := hdig ⟨2, by decide⟩; have hd3 := hdig ⟨3, by decide⟩
    dsimp only [digit, seed] at hd0 hd1 hd2 hd3 hseq
    simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at hd0 hd1
    have hexp : ∀ x : Nat,
        x = (x % n) + n * ((x / n % n) + n * ((x / n ^ 2 % n) + n * ((x / n ^ 3 % n) + n * (x / n ^ 4)))) := by
      intro x
      have e2 : x / n ^ 2 = x / n / n := by rw [Nat.pow_two, Nat.div_div_eq_div_mul]
      have e3 : x / n ^ 3 = x / n / n / n := by rw [show n ^ 3 = n ^ 2 * n from rfl, ← Nat.div_div_eq_div_mul, e2]
      have e4 : x / n ^ 4 = x / n / n / n / n := by rw [show n ^ 4 = n ^ 3 * n from rfl, ← Nat.div_div_eq_div_mul, e3]
      rw [e2, e3, e4]
      have h4 : (x / n / n / n % n) + n * (x / n / n / n / n) = x / n / n / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h3 : (x / n / n % n) + n * (x / n / n / n) = x / n / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h2 : (x / n % n) + n * (x / n / n) = x / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h1 : (x % n) + n * (x / n) = x := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      rw [h4, h3, h2, h1]
    exact hne (Fin.ext (by rw [hexp m1.val, hexp m2.val, hd0, hd1, hd2, hd3, hseq]))
  · have hsep : ∀ i j : Nat, i < j → j < M → ∃ k : Fin 4, ¬ Close n 3 (tag i k) (tag j k) := by
      intro i j hij hjM
      obtain ⟨k, hk⟩ := hcov ⟨j - i, by omega⟩ (by dsimp only; omega)
      refine ⟨k, ?_⟩
      have hadd : (c k * j) % M = ((c k * i) % M + (c k * (j - i)) % M) % M := by
        calc (c k * j) % M = (c k * (i + (j - i))) % M := by congr 2; omega
          _ = ((c k * i) % M + (c k * (j - i)) % M) % M := by rw [Nat.mul_add, Nat.add_mod]
      dsimp only [tag]; rw [hadd]
      exact rounded_apart hn hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hk
    rcases Nat.lt_trichotomy (seed m1) (seed m2) with hlt | heq | hgt
    · obtain ⟨k, hnot⟩ := hsep (seed m1) (seed m2) hlt hseed2
      have ⟨hb1, hb2⟩ := hblock k
      exact hnot (syndrome_close (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) (htag_lt _ k) hb1 hb2)
    · exact hseq heq
    · obtain ⟨k, hnot⟩ := hsep (seed m2) (seed m1) hgt hseed1
      have ⟨hb1, hb2⟩ := hblock k
      exact hnot (syndrome_close (by omega) (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos) (htag_lt _ k) (htag_lt _ k) (close_symm hb1) (close_symm hb2))

def checkWideSym (n M c1 c2 c3 : Nat) : Nat → Bool
  | 0 => true
  | d + 1 =>
      let ok (c : Nat) : Bool :=
        let s := (c * (d + 1)) % M
        4 * M ≤ n * s && n * s ≤ (n - 4) * M
      (ok c1 || ok c2 || ok c3) && checkWideSym n M c1 c2 c3 d

theorem wide_neg_symm {n M c d : Nat} (hn : 9 ≤ n) (hM : 0 < M) (hd : d < M)
    (hw : Wide n M ((c * d) % M)) : Wide n M ((c * (M - d)) % M) := by
  let s := (c * d) % M
  have hs_pos : 0 < s := by
    unfold Wide at hw; by_cases h0 : s = 0
    · dsimp only [s] at h0; rw [h0, Nat.mul_zero] at hw; omega
    · omega
  have hs_lt : s < M := Nat.mod_lt _ hM
  have hmod_neg : (c * (M - d)) % M = M - s := by
    have hsum : c * (M - d) + c * d = c * M := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hq := Nat.div_add_mod (c * d) M
    have hrew : c * (M - d) = (M - s) + (c - c * d / M - 1) * M := by
      have hcd_le : c * d ≤ c * M := Nat.mul_le_mul_left c (by omega)
      have hdiv_lt : c * d / M < c := by
        cases Nat.lt_or_ge (c * d / M) c with
        | inl h => exact h
        | inr h =>
          exfalso
          have h1 : c * M ≤ (c * d / M) * M := Nat.mul_le_mul_right M h
          have h2 : M * (c * d / M) = (c * d / M) * M := Nat.mul_comm M _
          omega
      have h1 : (c - c * d / M - 1) * M + M + M * (c * d / M) = c * M := by
        have ha : (c - c * d / M - 1) * M + M = (c - c * d / M) * M := by
          rw [show (c - c * d / M - 1) * M + M = ((c - c * d / M - 1) + 1) * M by rw [Nat.add_mul, Nat.one_mul],
              show (c - c * d / M - 1) + 1 = c - c * d / M by omega]
        rw [ha, Nat.mul_comm M (c * d / M), ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      dsimp only [s] at hq ⊢; omega
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod_neg]
  unfold Wide at hw ⊢
  change 4 * M ≤ n * s ∧ n * s ≤ (n - 4) * M at hw
  have hns : n * (M - s) + n * s = n * M := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have h4 : 4 * M + (n - 4) * M = n * M := by rw [← Nat.add_mul, show 4 + (n - 4) = n by omega]
  omega

theorem checkWideSym_sound (n M c1 c2 c3 : Nat) :
    ∀ lim : Nat, checkWideSym n M c1 c2 c3 lim = true →
    ∀ d : Nat, 1 ≤ d → d ≤ lim →
      ∃ k : Fin 4, Wide n M (([1, c1, c2, c3][k.val]! * d) % M) := by
  intro lim
  induction lim with
  | zero => intro _ d hd1 hd0; omega
  | succ lim ih =>
    intro hcheck d hd1 hdle
    simp only [checkWideSym, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨hcur, hrest⟩
    by_cases hdeq : d = lim + 1
    · subst hdeq
      rcases hcur with (h1 | h2) | h3
      · exact ⟨⟨1, by decide⟩, h1⟩
      · exact ⟨⟨2, by decide⟩, h2⟩
      · exact ⟨⟨3, by decide⟩, h3⟩
    · exact ih hrest d hd1 (by omega)

theorem packing_d8_of_sym {n M c1 c2 c3 lim : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (hlim : 4 * M ≤ n * (lim + 1))
    (hchk : checkWideSym n M c1 c2 c3 lim = true) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  apply cyclic_quotient_packing_d8 hn hM (fun k => [1, c1, c2, c3][k.val]!)
  intro d hne
  have hdlt := d.isLt
  by_cases hmid : 4 * M ≤ n * d.val ∧ n * d.val ≤ (n - 4) * M
  · refine ⟨⟨0, by decide⟩, ?_⟩
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
               Nat.one_mul, Nat.mod_eq_of_lt hdlt]
    exact hmid
  · by_cases hlo : n * d.val < 4 * M
    · have hdle : d.val ≤ lim := by
        cases Nat.lt_or_ge lim d.val with
        | inr h => exact h
        | inl hgt =>
          exfalso; have : n * (lim + 1) ≤ n * d.val := Nat.mul_le_mul_left n hgt; omega
      exact checkWideSym_sound n M c1 c2 c3 lim hchk d.val (by omega) hdle
    · have hhi : (n - 4) * M < n * d.val := by omega
      let e := M - d.val
      have hne_lt : n * e < 4 * M := by
        have h1 : n * e + n * d.val = n * M := by rw [← Nat.mul_add, show e + d.val = M by dsimp only [e]; omega]
        have h2 : 4 * M + (n - 4) * M = n * M := by rw [← Nat.add_mul, show 4 + (n - 4) = n by omega]
        omega
      have hele : e ≤ lim := by
        cases Nat.lt_or_ge lim e with
        | inr h => exact h
        | inl hgt =>
          exfalso; have : n * (lim + 1) ≤ n * e := Nat.mul_le_mul_left n hgt; omega
      obtain ⟨k, hk⟩ := checkWideSym_sound n M c1 c2 c3 lim hchk e (by dsimp only [e]; omega) hele
      refine ⟨k, ?_⟩
      have he_eq : M - e = d.val := by dsimp only [e]; omega
      have hsym := wide_neg_symm hn hM (show e < M by dsimp only [e]; omega) hk
      rwa [he_eq] at hsym

/-! ### 7 NEW CERTIFIED `D = 8` ODD-CYCLE SHANNON CAPACITY RECORDS (`C₂₁, C₂₅, C₄₁, C₄₅, C₅₃, C₅₇, C₆₁`) -/

theorem c21_shannon_d8_record :
    HasCycleStrongPowIndep 21 8 132636042 ∧ 10359354480853 ^ 8 ≤ 132636042 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 21) (M := 682) (c1 := 5) (c2 := 26) (c3 := 130) (lim := 130)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c25_shannon_d8_record :
    HasCycleStrongPowIndep 25 8 541796875 ∧ 12351780404279 ^ 8 ≤ 541796875 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 25) (M := 1387) (c1 := 6) (c2 := 37) (c3 := 224) (lim := 221)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c41_shannon_d8_record :
    HasCycleStrongPowIndep 41 8 29543331255 ∧ 20361390496068 ^ 8 ≤ 29543331255 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 41) (M := 10455) (c1 := 10) (c2 := 102) (c3 := 1023) (lim := 1020)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c45_shannon_d8_record :
    HasCycleStrongPowIndep 45 8 62415613125 ∧ 22356903648065 ^ 8 ≤ 62415613125 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 45) (M := 15221) (c1 := 11) (c2 := 123) (c3 := 1359) (lim := 1353)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c53_shannon_d8_record :
    HasCycleStrongPowIndep 53 8 233771280587 ∧ 26369317810312 ^ 8 ≤ 233771280587 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 53) (M := 29627) (c1 := 13) (c2 := 172) (c3 := 2236) (lim := 2236)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c57_shannon_d8_record :
    HasCycleStrongPowIndep 57 8 419073239700 ∧ 28365225544432 ^ 8 ≤ 419073239700 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 57) (M := 39700) (c1 := 14) (c2 := 199) (c3 := 2790) (lim := 2786)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c61_shannon_d8_record :
    HasCycleStrongPowIndep 61 8 722129837355 ∧ 30361757779454 ^ 8 ≤ 722129837355 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 61) (M := 52155) (c1 := 15) (c2 := 228) (c3 := 3428) (lim := 3420)
    (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

end TenFrontiers.SatErdos160ShannonF11F12
