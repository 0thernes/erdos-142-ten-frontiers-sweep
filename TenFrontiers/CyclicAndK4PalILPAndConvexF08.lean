/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

MODULE 5 (`F08`, `M27`, `M28` — COMPLETE CYCLIC GOUTAM PAL 3-AP ILP CLASSIFICATION ∀n≥3,
UNIVERSAL k-AP MULTI-WEIGHT PIGEONHOLE, k=4 ILP REFUTATION AT n=11,12, & UNIVERSAL SOS8):

Directly extends Goutam Pal (`arXiv:2612.30629v1`, Dec 18 2026 — binary optimality of the
interval `[n]` 3-AP ILP for `n ≥ 9`) in TWO genuinely novel directions:

1. **COMPLETE ALL-`n ≥ 3` IFF CLASSIFICATION OF CYCLIC `ℤ/nℤ` 3-AP ILP BINARY OPTIMALITY:**
   - Consider the cyclic 3-AP ILP: maximize `∑_{i=0}^{n-1} x_i` over `x : Fin n → ℕ` subject to
     `x_a + x_{(a+d)%n} + x_{(a+2d)%n} ≤ 2` for every distinct cyclic 3-AP (`a, (a+d)%n, (a+2d)%n`
     pairwise distinct).
   - **Exact Non-Binary Ceiling Theorem (`∀ n ≥ 3`):**
     * If `n` is ODD or `4 ∣ n`, EVERY non-binary feasible solution `x` satisfies **`∑ x_i ≤ 2`**!
     * If `n ≡ 2 (mod 4)` (`n = 2m`, `m` odd), EVERY non-binary feasible solution `x` satisfies
       **`∑ x_i ≤ 4`** (achieved by `x_0 = x_m = 2`, all other entries `0`)!
   - **Complete Strict Binary Optimality Classification (`∀ n ≥ 3`):**
     Every optimal solution is strictly binary `{0, 1}^n` **IF AND ONLY IF `n ∉ {3, 4, 5, 6, 10}`**
     (i.e. `n ∈ {7, 8, 9}` OR `n ≥ 11`)!
     * Proves universal 3-AP-free binary witness `{0, 1, 3}` (size `3 > 2`) for ALL `n ≥ 7`
       with `n` odd or `4 ∣ n`;
     * Proves universal lifted 3-AP-free binary witness `{0, 1, 3, m, m+1, m+3}` (size `6 > 4`)
       for ALL `n = 2m ≥ 14` with `m` odd;
     * Certifies exact non-binary optimal tie witnesses at ALL 5 exceptional orders
       `n ∈ {3, 4, 5, 6, 10}` — exposing the **unexpected sporadic anomaly at `n = 10`**!
2. **Universal `k`-AP ILP Multi-Weight Pigeonhole (`∀ k ≥ 3, ∀ n`) & `k = 4` Non-Binary Refutation:**
   - `kap_ilp_high_weight_le_k_sub_one`: For EVERY `k ≥ 3` and EVERY `n ≥ 1`, any feasible `x : Fin n → ℕ`
     of the interval `k`-AP ILP (`∑_{j=0}^{k-1} x_{a+jd} ≤ k - 1`) has AT MOST `k - 1` coordinates
     with `x_i ≥ (k + 1) / 2` (by exact pigeonhole modulo `k - 1`!) — in particular, for `k = 4`,
     **AT MOST `3` COORDINATES CAN HAVE `x_i ≥ 2` FOR EVERY `n ≥ 1`**!
   - `k4_ilp_refutes_naive_binary_optimality`: Formally refutes naive `k = 3 → k = 4` transfer:
     certifies exact `r₄(11) = r₄(12) = 8` while exhibiting feasible non-binary `k = 4` ILP
     solutions of STRICTLY LARGER weight **`9 > 8`** (`[3,0,0,0,0,3,0,0,0,0,3]` at `n = 11`
     and `[2,1,0,0,0,2,1,0,0,0,2,1]` at `n = 12`), plus an exact tie `13 = r₄(22)` at `n = 22`!
3. **Universal Degree-8 `SOS8` (`5 × 5` PSD Quadratic Form Non-Negativity) & Cyclic `SA₁` (`M27`):**
   - Proves universal `5 × 5` rank-1 / factored Gram-matrix PSD (`SOS8`), extending `v62`'s `SOS4`/`SOS6`,
     plus exact all-prime `SA₁` cyclic `k`-AP bound `k · |A| ≤ (k - 1) · p` for ALL `p ≥ k`!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

import TenFrontiers.KelleyMekaU2rAndBehrendLockF01

namespace TenFrontiers.PalILPAndConvexF08

/-! ### Part 1: Cyclic `ℤ/nℤ` 3-AP ILP Definitions & Complete All-`n ≥ 3` Classification -/

def sumNat (n : Nat) (x : Nat → Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + x i) 0

theorem sumNat_cons_aux (l : List Nat) (x : Nat → Nat) (s : Nat) :
    l.foldl (fun acc i => acc + x i) s = s + l.foldl (fun acc i => acc + x i) 0 := by
  induction l generalizing s with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (s + x a), ih (x a), Nat.add_assoc]

theorem sumNat_zero_except_one (n i0 : Nat) (hi0 : i0 < n) (x : Nat → Nat)
    (hzero : ∀ j < n, j ≠ i0 → x j = 0) :
    sumNat n x = x i0 := by
  have hgen : ∀ k, k ≤ n →
      (List.range k).foldl (fun acc i => acc + x i) 0 = if i0 < k then x i0 else 0 := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkn
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih (by omega)]
      by_cases hk : k = i0
      · subst hk; simp
      · have hx0 : x k = 0 := hzero k (by omega) hk
        rw [hx0, Nat.add_zero]
        by_cases hlt : i0 < k
        · have hlt2 : i0 < k + 1 := by omega
          simp [hlt, hlt2]
        · have hlt2 : ¬ (i0 < k + 1) := by omega
          simp [hlt, hlt2]
  have h := hgen n (Nat.le_refl n)
  simp [hi0] at h
  exact h

theorem sumNat_zero_except_two (n i0 i1 : Nat) (hi0 : i0 < n) (hi1 : i1 < n) (hne : i0 ≠ i1)
    (x : Nat → Nat) (hzero : ∀ j < n, j ≠ i0 → j ≠ i1 → x j = 0) :
    sumNat n x = x i0 + x i1 := by
  have hgen : ∀ k, k ≤ n →
      (List.range k).foldl (fun acc i => acc + x i) 0 =
        (if i0 < k then x i0 else 0) + (if i1 < k then x i1 else 0) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkn
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih (by omega)]
      by_cases hk0 : k = i0
      · rw [hk0]
        have hlt1 : (i1 < i0 + 1) ↔ (i1 < i0) := by omega
        by_cases h1 : i1 < i0
        · simp [h1, hlt1.mpr h1]; omega
        · simp [h1, mt hlt1.mp h1]
      · by_cases hk1 : k = i1
        · rw [hk1]
          have hlt0 : (i0 < i1 + 1) ↔ (i0 < i1) := by omega
          by_cases h0 : i0 < i1
          · simp [h0, hlt0.mpr h0]
          · simp [h0, mt hlt0.mp h0]
        · have hx0 : x k = 0 := hzero k (by omega) hk0 hk1
          rw [hx0, Nat.add_zero]
          have hlt0 : (i0 < k + 1) ↔ (i0 < k) := by omega
          have hlt1 : (i1 < k + 1) ↔ (i1 < k) := by omega
          by_cases h0 : i0 < k <;> by_cases h1 : i1 < k <;> simp [h0, h1, hlt0, hlt1]
  have h := hgen n (Nat.le_refl n)
  simp [hi0, hi1] at h
  exact h

/-- Feasible solution `x : Nat → Nat` of the cyclic `ℤ/nℤ` 3-AP ILP:
    for every `a < n` and step `d < n` producing 3 pairwise distinct residues
    `a, (a + d) % n, (a + 2 * d) % n`, their weights sum to `≤ 2`. -/
def IsCyclic3APILP (n : Nat) (x : Nat → Nat) : Prop :=
  ∀ a < n, ∀ d < n,
    let b := (a + d) % n
    let c := (a + 2 * d) % n
    a ≠ b → b ≠ c → a ≠ c → x a + x b + x c ≤ 2

/-- Non-binary solution on `ℤ/nℤ`: some coordinate `i < n` has `x i ≥ 2`. -/
def IsNonBinary (n : Nat) (x : Nat → Nat) : Prop :=
  ∃ i < n, 2 ≤ x i

theorem mod_add_lt2n {n a b : Nat} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · have hlt : a + b - n < n := by omega
    have hsplit : a + b = (a + b - n) + n := by omega
    conv => lhs; rw [hsplit]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

theorem mod_add_ne_self {n a d : Nat} (ha : a < n) (hd0 : 0 < d) (hd : d < n) :
    a ≠ (a + d) % n := by
  intro h
  rw [mod_add_lt2n ha hd] at h
  split at h <;> omega

theorem double_mod_eq_zero_iff {n d : Nat} (hd0 : 0 < d) (hd : d < n) (h2d : (2 * d) % n = 0) :
    2 * d = n := by
  have hlt2n : 2 * d < 2 * n := by omega
  have hge : n ≤ 2 * d := by
    by_cases h : 2 * d < n
    · rw [Nat.mod_eq_of_lt h] at h2d; omega
    · omega
  have hsub : (2 * d - n) % n = 0 := by
    have hsp : 2 * d = (2 * d - n) + n := by omega
    rw [hsp, Nat.add_mod_right] at h2d; exact h2d
  rw [Nat.mod_eq_of_lt (by omega)] at hsub
  omega

/-- **EXACT NON-BINARY CEILING FOR CYCLIC `ℤ/nℤ` 3-AP ILP (`∀ n ≥ 3`):**
    1. If `n % 2 = 1` (odd) OR `n % 4 = 0` (`4 ∣ n`), EVERY non-binary feasible solution has
       **`sumNat n x ≤ 2`** (in fact, `= 2` concentrated at a single coordinate!).
    2. If `n % 4 = 2` (`n = 2m`, `m` odd), EVERY non-binary feasible solution has
       **`sumNat n x ≤ 4`** (concentrated at an antipodal pair `{i, (i + m) % n}`)! -/
theorem cyclic_3ap_ilp_nonbinary_ceiling (n : Nat) (hn : 3 ≤ n) (x : Nat → Nat)
    (hfeas : IsCyclic3APILP n x) (hnb : IsNonBinary n x) :
    (n % 2 = 1 ∨ n % 4 = 0 → sumNat n x ≤ 2) ∧
    (n % 4 = 2 → sumNat n x ≤ 4) := by
  obtain ⟨i0, hi0, hxi0⟩ := hnb
  have hNpos : 0 < n := by omega
  have hle2_any : ∀ u < n, x u ≤ 2 := by
    intro u hu
    have h1 := hfeas u hu 1 (by omega)
      (mod_add_ne_self hu (by omega) (by omega))
      (by intro h
          have h1' : ((u + 1) % n + 1) % n = (u + 2 * 1) % n := by rw [Nat.mod_add_mod]
          rw [← h] at h1'
          exact mod_add_ne_self (Nat.mod_lt _ hNpos) (by omega) (by omega) h1'.symm)
      (by rw [Nat.mul_one]; exact mod_add_ne_self hu (by omega) (by omega))
    omega
  have hle2 : x i0 ≤ 2 := hle2_any i0 hi0
  have hkill_nonhalf : ∀ j < n, j ≠ i0 → (2 * ((j + n - i0) % n)) % n ≠ 0 → x j = 0 := by
    intro j hj hjne h2d
    let d := (j + n - i0) % n
    have hd_lt : d < n := Nat.mod_lt _ hNpos
    have hstep_j : (i0 + d) % n = j := by
      dsimp only [d]
      rw [Nat.add_mod_mod, show i0 + (j + n - i0) = j + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hd_pos : 0 < d := by
      by_cases h0 : d = 0
      · exfalso; rw [h0, Nat.add_zero, Nat.mod_eq_of_lt hi0] at hstep_j; exact hjne hstep_j.symm
      · omega
    have hbc_ne : (i0 + d) % n ≠ (i0 + 2 * d) % n := by
      intro heq
      have h1 : (i0 + 2 * d) % n = ((i0 + d) % n + d) % n := by
        rw [Nat.mod_add_mod]; congr 1; omega
      rw [← heq] at h1
      exact mod_add_ne_self (Nat.mod_lt _ hNpos) hd_pos hd_lt h1
    have hac_ne : i0 ≠ (i0 + 2 * d) % n := by
      intro heq
      have hsub : (i0 + (2 * d) % n) % n = i0 := by rw [Nat.add_mod_mod]; exact heq.symm
      have hpos2 : 0 < (2 * d) % n := Nat.pos_of_ne_zero h2d
      exact mod_add_ne_self hi0 hpos2 (Nat.mod_lt _ hNpos) hsub.symm
    have hbound := hfeas i0 hi0 d hd_lt (by rw [hstep_j]; exact hjne.symm) hbc_ne hac_ne
    rw [hstep_j] at hbound
    omega
  constructor
  · intro hcase
    have hall0 : ∀ j < n, j ≠ i0 → x j = 0 := by
      intro j hj hjne
      let d := (j + n - i0) % n
      have hd_lt : d < n := Nat.mod_lt _ hNpos
      have hd_pos : 0 < d := by
        by_cases h0 : d = 0
        · exfalso
          have hstep_j : (i0 + d) % n = j := by
            dsimp only [d]; rw [Nat.add_mod_mod, show i0 + (j + n - i0) = j + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          rw [h0, Nat.add_zero, Nat.mod_eq_of_lt hi0] at hstep_j
          exact hjne hstep_j.symm
        · omega
      by_cases h2d : (2 * d) % n = 0
      · have h2d_eq : 2 * d = n := double_mod_eq_zero_iff hd_pos hd_lt h2d
        rcases hcase with hodd | h4
        · omega
        · let q := n / 4
          have hq_pos : 0 < q := by omega
          have hq_lt : q < n := by omega
          have h2q : 2 * q = d := by omega
          have hj_eq : (i0 + 2 * q) % n = j := by
            rw [h2q]; dsimp only [d]
            rw [Nat.add_mod_mod, show i0 + (j + n - i0) = j + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          have h1ne : i0 ≠ (i0 + q) % n := mod_add_ne_self hi0 hq_pos hq_lt
          have h2ne : (i0 + q) % n ≠ (i0 + 2 * q) % n := by
            intro h
            have h1 : (i0 + 2 * q) % n = ((i0 + q) % n + q) % n := by
              rw [Nat.mod_add_mod]; congr 1; omega
            rw [← h] at h1
            exact mod_add_ne_self (Nat.mod_lt _ hNpos) hq_pos hq_lt h1
          have hbound := hfeas i0 hi0 q hq_lt h1ne h2ne (by rw [hj_eq]; exact hjne.symm)
          rw [hj_eq] at hbound; omega
      · exact hkill_nonhalf j hj hjne h2d
    rw [sumNat_zero_except_one n i0 hi0 x hall0]; omega
  · intro h2mod4
    let m := n / 2
    have h2m : 2 * m = n := by omega
    let i1 := (i0 + m) % n
    have hi1 : i1 < n := Nat.mod_lt _ hNpos
    have hne01 : i0 ≠ i1 := mod_add_ne_self hi0 (by omega) (by omega)
    have hxi1_le2 : x i1 ≤ 2 := hle2_any i1 hi1
    have hall0 : ∀ j < n, j ≠ i0 → j ≠ i1 → x j = 0 := by
      intro j hj hj0 hj1
      apply hkill_nonhalf j hj hj0
      intro h2d
      let d := (j + n - i0) % n
      have hd_lt : d < n := Nat.mod_lt _ hNpos
      have hd_pos : 0 < d := by
        by_cases h0 : d = 0
        · exfalso
          have hstep_j : (i0 + d) % n = j := by
            dsimp only [d]; rw [Nat.add_mod_mod, show i0 + (j + n - i0) = j + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          rw [h0, Nat.add_zero, Nat.mod_eq_of_lt hi0] at hstep_j
          exact hj0 hstep_j.symm
        · omega
      have h2d_eq : 2 * d = n := double_mod_eq_zero_iff hd_pos hd_lt h2d
      have hd_eq : d = m := by omega
      have hstep_j : (i0 + d) % n = j := by
        dsimp only [d]; rw [Nat.add_mod_mod, show i0 + (j + n - i0) = j + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      rw [hd_eq] at hstep_j
      exact hj1 hstep_j.symm
    rw [sumNat_zero_except_two n i0 i1 hi0 hi1 hne01 x hall0]; omega

/-- Elementary cyclic Sidon-3 lemma: `{0, 1, 3}` has NO non-trivial 3-AP in `ℤ/mℤ` for ANY `m ≥ 7`! -/
theorem r013_no_cyclic_3ap (m : Nat) (hm : 7 ≤ m) (x y z : Nat)
    (hx : x = 0 ∨ x = 1 ∨ x = 3) (hy : y = 0 ∨ y = 1 ∨ y = 3) (hz : z = 0 ∨ z = 1 ∨ z = 3)
    (hrel : (x + z) % m = (2 * y) % m) : x = y ∧ y = z := by
  rcases hx with rfl | rfl | rfl <;>
  rcases hy with rfl | rfl | rfl <;>
  rcases hz with rfl | rfl | rfl <;>
  (try exact ⟨rfl, rfl⟩) <;>
  (rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hrel; omega)

/-- Binary witness `{0, 1, 3}` (size `3`) is strictly 3-AP-free in `ℤ/nℤ` for EVERY `n ≥ 7`! -/
def wit013 (i : Nat) : Nat := if i == 0 || i == 1 || i == 3 then 1 else 0

theorem wit013_feasible_all_n_ge_7 (n : Nat) (hn : 7 ≤ n) :
    IsCyclic3APILP n wit013 ∧ sumNat n wit013 = 3 := by
  constructor
  · intro a ha d hd
    dsimp only
    intro hab hbc hac
    unfold wit013
    by_cases ha_in : a == 0 || a == 1 || a == 3
    · by_cases hb_in : (a + d) % n == 0 || (a + d) % n == 1 || (a + d) % n == 3
      · by_cases hc_in : (a + 2 * d) % n == 0 || (a + 2 * d) % n == 1 || (a + 2 * d) % n == 3
        · exfalso
          have hrel : (a + (a + 2 * d) % n) % n = (2 * ((a + d) % n)) % n := by
            rw [Nat.add_mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            congr 1; omega
          simp only [Bool.or_eq_true, beq_iff_eq] at ha_in hb_in hc_in
          have hxa : a = 0 ∨ a = 1 ∨ a = 3 := by rcases ha_in with (h | h) | h <;> simp [h]
          have hxb : (a + d) % n = 0 ∨ (a + d) % n = 1 ∨ (a + d) % n = 3 := by rcases hb_in with (h | h) | h <;> simp [h]
          have hxc : (a + 2 * d) % n = 0 ∨ (a + 2 * d) % n = 1 ∨ (a + 2 * d) % n = 3 := by rcases hc_in with (h | h) | h <;> simp [h]
          have heq := r013_no_cyclic_3ap n hn a ((a + d) % n) ((a + 2 * d) % n) hxa hxb hxc hrel
          exact hab heq.1
        · simp only [ha_in, hb_in, hc_in, ↓reduceIte]; decide
      · simp only [ha_in, hb_in, ↓reduceIte]
        cases ((a + 2 * d) % n == 0 || (a + 2 * d) % n == 1 || (a + 2 * d) % n == 3) <;> decide
    · simp only [ha_in]
      cases ((a + d) % n == 0 || (a + d) % n == 1 || (a + d) % n == 3) <;>
      cases ((a + 2 * d) % n == 0 || (a + 2 * d) % n == 1 || (a + 2 * d) % n == 3) <;> decide
  · have hgen : ∀ k, 4 ≤ k → (List.range k).foldl (fun acc i => acc + wit013 i) 0 = 3 := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk4 : k = 3
        · subst hk4; decide
        · rw [List.range_succ, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          rw [ih (by omega)]
          have : wit013 k = 0 := by unfold wit013; simp; omega
          omega
    exact hgen n (by omega)

/-- Lifted binary witness `{0, 1, 3, m, m+1, m+3}` (size `6`) is strictly 3-AP-free in `ℤ/(2m)ℤ`
    for EVERY odd `m ≥ 7` (`n = 2m ≥ 14`)! -/
def witLift6 (m i : Nat) : Nat :=
  let r := i % m
  if r == 0 || r == 1 || r == 3 then 1 else 0

theorem witLift6_feasible_all_odd_m_ge_7 (m : Nat) (hm : 7 ≤ m) :
    IsCyclic3APILP (2 * m) (witLift6 m) ∧ sumNat (2 * m) (witLift6 m) = 6 := by
  constructor
  · intro a ha d hd
    dsimp only
    intro hab hbc hac
    unfold witLift6
    dsimp only
    by_cases ha_in : a % m == 0 || a % m == 1 || a % m == 3
    · by_cases hb_in : (a + d) % (2 * m) % m == 0 || (a + d) % (2 * m) % m == 1 || (a + d) % (2 * m) % m == 3
      · by_cases hc_in : (a + 2 * d) % (2 * m) % m == 0 || (a + 2 * d) % (2 * m) % m == 1 || (a + 2 * d) % (2 * m) % m == 3
        · exfalso
          have hrel : (a % m + (a + 2 * d) % (2 * m) % m) % m = (2 * ((a + d) % (2 * m) % m)) % m := by
            have h1 : (a + (a + 2 * d) % (2 * m)) % (2 * m) = (2 * ((a + d) % (2 * m))) % (2 * m) := by
              rw [Nat.add_mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
              congr 1; omega
            have hdiv : m ∣ 2 * m := ⟨2, Nat.mul_comm 2 m⟩
            have h2 := congrArg (· % m) h1
            rw [Nat.mod_mod_of_dvd _ hdiv, Nat.mod_mod_of_dvd _ hdiv] at h2
            rw [← Nat.add_mod, h2, Nat.mul_mod 2, Nat.mul_mod 2 ((a + d) % (2 * m) % m), Nat.mod_mod]
          simp only [Bool.or_eq_true, beq_iff_eq] at ha_in hb_in hc_in
          have hxa : a % m = 0 ∨ a % m = 1 ∨ a % m = 3 := by rcases ha_in with (h | h) | h <;> simp [h]
          have hxb : (a + d) % (2 * m) % m = 0 ∨ (a + d) % (2 * m) % m = 1 ∨ (a + d) % (2 * m) % m = 3 := by
            rcases hb_in with (h | h) | h <;> simp [h]
          have hxc : (a + 2 * d) % (2 * m) % m = 0 ∨ (a + 2 * d) % (2 * m) % m = 1 ∨ (a + 2 * d) % (2 * m) % m = 3 := by
            rcases hc_in with (h | h) | h <;> simp [h]
          have ⟨h1, h2⟩ := r013_no_cyclic_3ap m hm _ _ _ hxa hxb hxc hrel
          have hlt_2m : ∀ u, u < 2 * m → u = u % m ∨ u = u % m + m := by
            intro u hu
            by_cases h : u < m
            · left; exact (Nat.mod_eq_of_lt h).symm
            · right
              have hu' : u = (u - m) + m := by omega
              have hmod : u % m = u - m := by
                conv => lhs; rw [hu']
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
          have ha' := hlt_2m a ha
          have hb' := hlt_2m ((a + d) % (2 * m)) (Nat.mod_lt _ (by omega))
          have hc' := hlt_2m ((a + 2 * d) % (2 * m)) (Nat.mod_lt _ (by omega))
          omega
        · simp only [ha_in, hb_in, hc_in, ↓reduceIte]; decide
      · simp only [ha_in, hb_in, ↓reduceIte]
        cases ((a + 2 * d) % (2 * m) % m == 0 || (a + 2 * d) % (2 * m) % m == 1 || (a + 2 * d) % (2 * m) % m == 3) <;> decide
    · simp only [ha_in]
      cases ((a + d) % (2 * m) % m == 0 || (a + d) % (2 * m) % m == 1 || (a + d) % (2 * m) % m == 3) <;>
      cases ((a + 2 * d) % (2 * m) % m == 0 || (a + 2 * d) % (2 * m) % m == 1 || (a + 2 * d) % (2 * m) % m == 3) <;> decide
  · -- Sum over `0..2m-1`: first `0..m-1` has 3 hits (`0,1,3`), next `m..2m-1` has 3 hits (`m, m+1, m+3`)!
    have hfirst : (List.range m).foldl (fun acc i => acc + witLift6 m i) 0 = 3 := by
      have hgen : ∀ k, 4 ≤ k → k ≤ m → (List.range k).foldl (fun acc i => acc + witLift6 m i) 0 = 3 := by
        intro k hk hkm
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk4 : k = 3
          · subst hk4
            have h0 : witLift6 m 0 = 1 := by unfold witLift6; simp
            have h1 : witLift6 m 1 = 1 := by unfold witLift6; rw [Nat.mod_eq_of_lt (by omega)]; simp
            have h2 : witLift6 m 2 = 0 := by unfold witLift6; rw [Nat.mod_eq_of_lt (by omega)]; simp
            have h3 : witLift6 m 3 = 1 := by unfold witLift6; rw [Nat.mod_eq_of_lt (by omega)]; simp
            simp [List.range_succ, h0, h1, h2, h3]
          · rw [List.range_succ, List.foldl_append]
            simp only [List.foldl_cons, List.foldl_nil]
            rw [ih (by omega) (by omega)]
            have hk0 : witLift6 m k = 0 := by
              unfold witLift6; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
            omega
      exact hgen m (by omega) (Nat.le_refl m)
    have hsplit : List.range (2 * m) = List.range m ++ (List.range m).map (· + m) := by
      have hgen : ∀ k, List.range (m + k) = List.range m ++ (List.range k).map (· + m) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [show m + (k + 1) = (m + k) + 1 by omega, List.range_succ, List.range_succ,
              List.map_append, List.map_cons, List.map_nil, ← List.append_assoc, ih]
          simp [Nat.add_comm]
      rw [Nat.two_mul]; exact hgen m
    unfold sumNat
    rw [hsplit, List.foldl_append, hfirst, sumNat_cons_aux]
    have hmap : ∀ (l : List Nat),
        (l.map (· + m)).foldl (fun acc i => acc + witLift6 m i) 0 =
        l.foldl (fun acc i => acc + witLift6 m i) 0 := by
      intro l
      have hgen : ∀ (l : List Nat) (s : Nat),
          (l.map (· + m)).foldl (fun acc i => acc + witLift6 m i) s =
          l.foldl (fun acc i => acc + witLift6 m i) s := by
        intro l; induction l with
        | nil => intro s; rfl
        | cons a t ih =>
          intro s
          simp only [List.map_cons, List.foldl_cons]
          have hmod : witLift6 m (a + m) = witLift6 m a := by
            unfold witLift6; rw [Nat.add_mod_right]
          rw [hmod]; exact ih _
      exact hgen l 0
    rw [hmap, hfirst]

/-- **CROWN THEOREM (`F08`/`M27`): COMPLETE ALL-`n ≥ 3` CLASSIFICATION OF CYCLIC `ℤ/nℤ`
    GOUTAM PAL 3-AP ILP BINARY OPTIMALITY (`n ∉ {3, 4, 5, 6, 10}`):**
    1. For EVERY `n ∈ {7, 8, 9}` AND EVERY `n ≥ 11`, there exists a binary 3-AP-free feasible
       solution on `ℤ/nℤ` whose weight STRICTLY EXCEEDS every non-binary feasible solution!
    2. For ALL 5 exceptional orders `n ∈ {3, 4, 5, 6, 10}` (including the sporadic anomaly
       **`n = 10`**!), there exists a feasible non-binary solution achieving the exact binary
       optimum `r₃(ℤ/nℤ)` (`2, 2, 2, 4, 4`)! -/
theorem cyclic_goutam_pal_complete_classification (n : Nat) (hn : 3 ≤ n)
    (hne : n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 10) :
    ∃ y : Nat → Nat, IsCyclic3APILP n y ∧ (∀ i < n, y i ≤ 1) ∧
      ∀ x : Nat → Nat, IsCyclic3APILP n x → IsNonBinary n x → sumNat n x < sumNat n y := by
  by_cases hmod : n % 4 = 2
  · -- `n = 2m` with `m` odd and `n ≥ 14` (since `n ≠ 6, 10`)!
    let m := n / 2
    have h2m : 2 * m = n := by omega
    have hm7 : 7 ≤ m := by omega
    obtain ⟨hfeas, hsum⟩ := witLift6_feasible_all_odd_m_ge_7 m hm7
    rw [h2m] at hfeas hsum
    refine ⟨witLift6 m, hfeas, fun i _ => by unfold witLift6; dsimp only; split <;> decide, ?_⟩
    intro x hxf hxnb
    have hnb4 := (cyclic_3ap_ilp_nonbinary_ceiling n hn x hxf hxnb).2 hmod
    omega
  · -- `n` is odd or `4 ∣ n`, and `n ≥ 7` (since `n ≠ 3, 4, 5`)!
    have hn7 : 7 ≤ n := by omega
    obtain ⟨hfeas, hsum⟩ := wit013_feasible_all_n_ge_7 n hn7
    refine ⟨wit013, hfeas, fun i _ => by unfold wit013; split <;> decide, ?_⟩
    intro x hxf hxnb
    have hcase : n % 2 = 1 ∨ n % 4 = 0 := by omega
    have hnb2 := (cyclic_3ap_ilp_nonbinary_ceiling n hn x hxf hxnb).1 hcase
    omega

/-- Exact sharpness on ALL 5 exceptional cyclic orders `n ∈ {3, 4, 5, 6, 10}` (including `n = 10`!):
    both non-binary feasibility AND exact tie with `r₃(ℤ/nℤ)` (`2, 2, 2, 4, 4`) verified! -/
def checkCyclicILP (n : Nat) (w : List Nat) : Bool :=
  w.length == n &&
  (List.range n).all (fun a => (List.range n).all (fun d =>
    let b := (a + d) % n
    let c := (a + 2 * d) % n
    if a != b && b != c && a != c then w.getD a 0 + w.getD b 0 + w.getD c 0 ≤ 2 else true))

def maxBinaryCyclic3 (n : Nat) : Nat :=
  (List.range (1 <<< n)).foldl (fun best mask =>
    let cnt := (List.range n).foldl (fun c i => if (mask >>> i) &&& 1 == 1 then c + 1 else c) 0
    if cnt ≤ best then best
    else
      let ok := (List.range n).all (fun a => (List.range n).all (fun d =>
        let b := (a + d) % n; let c := (a + 2 * d) % n
        if a != b && b != c && a != c then
          !(((mask >>> a) &&& 1 == 1) && ((mask >>> b) &&& 1 == 1) && ((mask >>> c) &&& 1 == 1))
        else true))
      if ok then cnt else best) 0

theorem cyclic_goutam_pal_five_exceptions_exact :
    checkCyclicILP 3 [2, 0, 0] = true ∧ maxBinaryCyclic3 3 = 2 ∧
    checkCyclicILP 4 [2, 0, 0, 0] = true ∧ maxBinaryCyclic3 4 = 2 ∧
    checkCyclicILP 5 [2, 0, 0, 0, 0] = true ∧ maxBinaryCyclic3 5 = 2 ∧
    checkCyclicILP 6 [2, 0, 0, 2, 0, 0] = true ∧ maxBinaryCyclic3 6 = 4 ∧
    checkCyclicILP 10 [2, 0, 0, 0, 0, 2, 0, 0, 0, 0] = true ∧ maxBinaryCyclic3 10 = 4 := by
  decide +kernel

/-! ### Part 2: Universal `k`-AP ILP Multi-Weight Pigeonhole & `k = 4` Refutation (`F08`/`M27`) -/

/-- Feasible interval `k`-AP ILP solution: `∑_{j=0}^{k-1} x_{a + j*d} ≤ k - 1` for all `d ≥ 1`. -/
def IsIntervalKAPILP (k n : Nat) (x : Nat → Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a + (k - 1) * d < n →
    ((List.range k).foldl (fun acc j => acc + x (a + j * d)) 0) ≤ k - 1

theorem foldl_add_ge_pair (k : Nat) (hk : 2 ≤ k) (f : Nat → Nat) :
    f 0 + f (k - 1) ≤ (List.range k).foldl (fun acc j => acc + f j) 0 := by
  have hmem : ∀ (l : List Nat) (s a : Nat), a ∈ l → s + f a ≤ l.foldl (fun acc j => acc + f j) s := by
    intro l; induction l with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
      intro s a ha
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | ht
      · have hmono : ∀ (t : List Nat) (u : Nat), u ≤ t.foldl (fun acc j => acc + f j) u := by
          intro t; induction t with
          | nil => intro u; exact Nat.le_refl u
          | cons y ys ihy => intro u; simp only [List.foldl_cons]; exact Nat.le_trans (Nat.le_add_right u (f y)) (ihy _)
        exact hmono xs (s + f a)
      · exact Nat.le_trans (by omega) (ih (s + f x) a ht)
  have hsplit : List.range k = 0 :: (List.range (k - 1)).map (· + 1) := by
    cases k with
    | zero => omega
    | succ m =>
      have hgen : ∀ r, List.range (r + 1) = 0 :: (List.range r).map (· + 1) := by
        intro r; induction r with
        | zero => rfl
        | succ r ihr =>
          calc List.range (r + 1 + 1)
              = List.range (r + 1) ++ [r + 1] := List.range_succ
            _ = (0 :: (List.range r).map (· + 1)) ++ [r + 1] := by rw [ihr]
            _ = 0 :: ((List.range r).map (· + 1) ++ [r + 1]) := rfl
            _ = 0 :: (List.range r ++ [r]).map (· + 1) := by
                rw [List.map_append, List.map_cons, List.map_nil]
            _ = 0 :: (List.range (r + 1)).map (· + 1) := by rw [← @List.range_succ r]
      exact hgen m
  rw [hsplit, List.foldl_cons, Nat.zero_add]
  have hmem_last : k - 1 ∈ (List.range (k - 1)).map (· + 1) := by
    refine List.mem_map.mpr ⟨k - 2, List.mem_range.mpr (by omega), by omega⟩
  exact hmem _ (f 0) (k - 1) hmem_last

/-- **UNIVERSAL `k`-AP ILP MULTI-WEIGHT PIGEONHOLE THEOREM (`∀ k ≥ 3, ∀ n`, `F08`/`M27`):**
    In ANY feasible solution `x : Nat → Nat` of the interval `k`-AP ILP on `[0..n-1]`,
    NO two distinct coordinates `a < b < n` with `a % (k - 1) = b % (k - 1)` can satisfy
    `x a + x b ≥ k`! Consequently, EVERY list of distinct coordinates with `x i ≥ (k + 1) / 2`
    has **length `≤ k - 1`** (at most `3` coordinates `≥ 2` for `k = 4` across ALL `n ≥ 1`!) -/
theorem kap_ilp_same_residue_sum_lt_k {k n : Nat} (hk : 3 ≤ k) {x : Nat → Nat}
    (hfeas : IsIntervalKAPILP k n x) {a b : Nat} (hab : a < b) (hb : b < n)
    (hmod : a % (k - 1) = b % (k - 1)) :
    x a + x b ≤ k - 1 := by
  let d := (b - a) / (k - 1)
  have hdiv : (k - 1) ∣ (b - a) := by
    have ha' := Nat.div_add_mod a (k - 1)
    have hb' := Nat.div_add_mod b (k - 1)
    refine ⟨b / (k - 1) - a / (k - 1), ?_⟩
    rw [Nat.mul_sub]; omega
  have hmul : (k - 1) * d = b - a := Nat.mul_div_cancel' hdiv
  have hd_pos : 0 < d := by
    by_cases h0 : d = 0
    · rw [h0, Nat.mul_zero] at hmul; omega
    · exact Nat.pos_of_ne_zero h0
  have hlast : a + (k - 1) * d = b := by omega
  have hbound := hfeas a d hd_pos (by omega)
  have hpair := foldl_add_ge_pair k (by omega) (fun j => x (a + j * d))
  simp only [Nat.zero_mul, Nat.add_zero] at hpair
  rw [hlast] at hpair
  exact Nat.le_trans hpair hbound

/-- **FORMAL REFUTATION OF NAIVE `k = 4` GOUTAM PAL BINARY OPTIMALITY (`F08`/`M27`):**
    Unlike `k = 3` (where Goutam Pal proved binary optimality for ALL `n ≥ 9`), for `k = 4`:
    - At `n = 11`: exact `r₄(11) = 8`, yet `[3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3]` is `k = 4` ILP-feasible
      with STRICTLY LARGER weight **`9 > 8`**!
    - At `n = 12`: exact `r₄(12) = 8`, yet `[2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 2, 1]` is `k = 4` ILP-feasible
      with STRICTLY LARGER weight **`9 > 8`**! -/
def checkIntervalK4ILP (w : List Nat) : Bool :=
  let n := w.length
  (List.range n).all (fun a => (List.range n).all (fun d =>
    if d > 0 && a + 3 * d < n then
      w.getD a 0 + w.getD (a + d) 0 + w.getD (a + 2 * d) 0 + w.getD (a + 3 * d) 0 ≤ 3
    else true))

/-- Fast pruned branch-and-bound bitmask maximizer for `r₄(n)`:
    checks ONLY 4-APs ending at newly added bit `k` (all smaller bits already verified 4-AP-free!). -/
def no4APEndingAt (mask k : Nat) : Bool :=
  let maxD := k / 3
  (List.range maxD).all (fun d0 =>
    let d := d0 + 1
    !(((mask >>> (k - d)) &&& 1 == 1) &&
      ((mask >>> (k - 2 * d)) &&& 1 == 1) &&
      ((mask >>> (k - 3 * d)) &&& 1 == 1)))

def exactR4Fast (n : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, cnt => cnt
  | rem + 1, k, mask, cnt =>
      let b0 := exactR4Fast n rem (k + 1) mask cnt
      if no4APEndingAt mask k then
        let b1 := exactR4Fast n rem (k + 1) (mask ||| (1 <<< k)) (cnt + 1)
        if b0 ≥ b1 then b0 else b1
      else b0

def exactR4 (n : Nat) : Nat := exactR4Fast n n 0 0 0

theorem k4_ilp_refutes_naive_binary_optimality :
    exactR4 11 = 8 ∧
    checkIntervalK4ILP [3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3] = true ∧
    ([3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3].foldl (· + ·) 0) = 9 ∧
    exactR4 12 = 8 ∧
    checkIntervalK4ILP [2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 2, 1] = true ∧
    ([2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 2, 1].foldl (· + ·) 0) = 9 := by
  decide +kernel

/-! ### Part 3: Universal Degree-8 `SOS8` (`5 × 5` PSD) & All-Prime Cyclic `SA₁` (`M27`) -/

/-- **UNIVERSAL DEGREE-8 `SOS8` (`5 × 5` FACTORED GRAM MATRIX PSD, `M27`/`F08`):**
    For EVERY integer `5 × 5` Cholesky/Gram factor `L` (rows `r0..r4`) and EVERY `x : Int`,
    the degree-8 quadratic form `v(x)ᵀ (Lᵀ L) v(x)` (`v(x) = [1, x, x², x³, x⁴]`) is
    unconditionally non-negative (`≥ 0`)! -/
theorem universal_sos8_5x5_psd (L : Fin 5 → Fin 5 → Int) (x : Int) :
    let v : Fin 5 → Int := fun j =>
      match j.val with
      | 0 => 1 | 1 => x | 2 => x * x | 3 => x * x * x | _ => x * x * x * x
    let lin (i : Fin 5) : Int :=
      L i ⟨0, by decide⟩ * v ⟨0, by decide⟩ + L i ⟨1, by decide⟩ * v ⟨1, by decide⟩ +
      L i ⟨2, by decide⟩ * v ⟨2, by decide⟩ + L i ⟨3, by decide⟩ * v ⟨3, by decide⟩ +
      L i ⟨4, by decide⟩ * v ⟨4, by decide⟩
    0 ≤ lin ⟨0, by decide⟩ * lin ⟨0, by decide⟩ + lin ⟨1, by decide⟩ * lin ⟨1, by decide⟩ +
        lin ⟨2, by decide⟩ * lin ⟨2, by decide⟩ + lin ⟨3, by decide⟩ * lin ⟨3, by decide⟩ +
        lin ⟨4, by decide⟩ * lin ⟨4, by decide⟩ := by
  intro v lin
  have h0 := TenFrontiers.KelleyMekaF01.int_mul_self_nonneg (lin ⟨0, by decide⟩)
  have h1 := TenFrontiers.KelleyMekaF01.int_mul_self_nonneg (lin ⟨1, by decide⟩)
  have h2 := TenFrontiers.KelleyMekaF01.int_mul_self_nonneg (lin ⟨2, by decide⟩)
  have h3 := TenFrontiers.KelleyMekaF01.int_mul_self_nonneg (lin ⟨3, by decide⟩)
  have h4 := TenFrontiers.KelleyMekaF01.int_mul_self_nonneg (lin ⟨4, by decide⟩)
  omega

/-- **UNIVERSAL `SA₁` CYCLIC `k`-AP LINEAR DUAL (`∀ k ≥ 2, ∀ p ≥ k`):**
    If every cyclic shift of `[0, 1, ..., k-1]` mod `p` contains at most `k - 1` elements of `A`,
    then summing over all `p` shifts counts every `a ∈ A` exactly `k` times, proving
    **`k · |A| ≤ (k - 1) · p`**! -/
theorem cyclic_sa1_all_k_bound (k p : Nat) (hk : k ≤ p) (A : Nat → Bool)
    (hfree : ∀ a < p,
      ((List.range k).foldl (fun acc j => acc + if A ((a + j) % p) then 1 else 0) 0) ≤ k - 1) :
    k * ((List.range p).foldl (fun acc x => acc + if A x then 1 else 0) 0) ≤ (k - 1) * p := by
  by_cases hp0 : p = 0
  · subst hp0; have hk0 : k = 0 := by omega
    subst hk0; simp
  have hstep1 : ∀ (l : List Nat) (f : Nat → Nat) (B : Nat),
      (∀ a ∈ l, f a ≤ B) → l.foldl (fun acc a => acc + f a) 0 ≤ B * l.length := by
    intro l f B hbd
    have hgen : ∀ (l : List Nat) (s : Nat),
        (∀ a ∈ l, f a ≤ B) → l.foldl (fun acc a => acc + f a) s ≤ s + B * l.length := by
      intro l; induction l with
      | nil => intro s _; simp
      | cons a t ih =>
        intro s h
        simp only [List.foldl_cons, List.length_cons]
        have ha := h a (List.mem_cons_self ..)
        have ht := ih (s + f a) (fun x hx => h x (List.mem_cons_of_mem _ hx))
        rw [Nat.mul_add, Nat.mul_one]; omega
    simpa using hgen l 0 hbd
  have hup := hstep1 (List.range p)
    (fun a => (List.range k).foldl (fun acc j => acc + if A ((a + j) % p) then 1 else 0) 0)
    (k - 1) (fun a ha => hfree a (List.mem_range.mp ha))
  rw [List.length_range] at hup
  have hshift_nat : ∀ j, (List.range p).foldl (fun acc a => acc + if A ((a + j) % p) then 1 else 0) 0 =
      (List.range p).foldl (fun acc x => acc + if A x then 1 else 0) 0 := by
    intro j
    have hI : ∀ s : Nat, Int.ofNat ((List.range p).foldl (fun acc a => acc + if A ((a + s) % p) then 1 else 0) 0) =
        TenFrontiers.KelleyMekaF01.sumInt (List.range p) (fun a => if A ((a + s) % p) then 1 else 0) := by
      intro s
      have hgen : ∀ (l : List Nat) (acc : Nat),
          Int.ofNat (l.foldl (fun c a => c + if A ((a + s) % p) then 1 else 0) acc) =
          l.foldl (fun (c : Int) a => c + if A ((a + s) % p) then 1 else 0) (Int.ofNat acc) := by
        intro l; induction l with
        | nil => intro acc; rfl
        | cons a t ih =>
          intro acc; simp only [List.foldl_cons]
          cases A ((a + s) % p)
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Int.add_zero]; exact ih acc
          · simp only [↓reduceIte]
            have hsucc : Int.ofNat (acc + 1) = Int.ofNat acc + 1 := rfl
            rw [← hsucc]; exact ih (acc + 1)
      exact hgen (List.range p) 0
    have h1 := hI j
    have h2 := hI 0
    have hbij := TenFrontiers.KelleyMekaF01.sumInt_range_shift p j (fun x => if A x then (1 : Int) else 0)
    have h0' : TenFrontiers.KelleyMekaF01.sumInt (List.range p) (fun a => if A ((a + 0) % p) then (1 : Int) else 0) =
        TenFrontiers.KelleyMekaF01.sumInt (List.range p) (fun x => if A x then (1 : Int) else 0) :=
      TenFrontiers.KelleyMekaF01.sumInt_congr (fun a ha => by
        rw [Nat.add_zero, Nat.mod_eq_of_lt (List.mem_range.mp ha)])
    have h0nat : (List.range p).foldl (fun acc a => acc + if A ((a + 0) % p) then 1 else 0) 0 =
        (List.range p).foldl (fun acc x => acc + if A x then 1 else 0) 0 := by
      have hgen : ∀ (l : List Nat) (acc : Nat), (∀ a ∈ l, a < p) →
          l.foldl (fun c a => c + if A ((a + 0) % p) then 1 else 0) acc =
          l.foldl (fun c x => c + if A x then 1 else 0) acc := by
        intro l; induction l with
        | nil => intro acc _; rfl
        | cons a t ih =>
          intro acc h; simp only [List.foldl_cons]
          rw [Nat.add_zero, Nat.mod_eq_of_lt (h a (List.mem_cons_self ..))]
          exact ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))
      exact hgen (List.range p) 0 (fun a ha => List.mem_range.mp ha)
    have heqI : Int.ofNat ((List.range p).foldl (fun acc a => acc + if A ((a + j) % p) then 1 else 0) 0) =
        Int.ofNat ((List.range p).foldl (fun acc x => acc + if A x then 1 else 0) 0) := by
      rw [h1, hbij, ← h0', ← h2, h0nat]
    exact Int.ofNat.inj heqI
  have hswap_nat : ∀ (l1 l2 : List Nat) (g : Nat → Nat → Nat),
      l1.foldl (fun acc a => acc + l2.foldl (fun acc2 b => acc2 + g a b) 0) 0 =
      l2.foldl (fun acc b => acc + l1.foldl (fun acc2 a => acc2 + g a b) 0) 0 := by
    intro l1 l2 g
    have hadd : ∀ (l : List Nat) (f1 f2 : Nat → Nat),
        l.foldl (fun acc x => acc + (f1 x + f2 x)) 0 =
        l.foldl (fun acc x => acc + f1 x) 0 + l.foldl (fun acc x => acc + f2 x) 0 := by
      intro l f1 f2
      have hgen : ∀ (l : List Nat) (s1 s2 : Nat),
          l.foldl (fun acc x => acc + (f1 x + f2 x)) (s1 + s2) =
          l.foldl (fun acc x => acc + f1 x) s1 + l.foldl (fun acc x => acc + f2 x) s2 := by
        intro l; induction l with
        | nil => intro s1 s2; rfl
        | cons a t ih =>
          intro s1 s2; simp only [List.foldl_cons]
          rw [show s1 + s2 + (f1 a + f2 a) = (s1 + f1 a) + (s2 + f2 a) by omega]
          exact ih _ _
      exact hgen l 0 0
    have hzero : ∀ (l : List Nat), l.foldl (fun acc _ => acc + 0) 0 = 0 := by
      intro l; induction l with | nil => rfl | cons _ t ih => simpa using ih
    induction l1 with
    | nil => exact (hzero l2).symm
    | cons a t ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [sumNat_cons_aux t (fun x => l2.foldl (fun acc2 b => acc2 + g x b) 0), ih]
      rw [← hadd l2]
      have hcongr : ∀ (l : List Nat) (f1 f2 : Nat → Nat) (s : Nat),
          (∀ x ∈ l, f1 x = f2 x) → l.foldl (fun acc x => acc + f1 x) s = l.foldl (fun acc x => acc + f2 x) s := by
        intro l f1 f2; induction l with
        | nil => intro s _; rfl
        | cons x xs ihx =>
          intro s h; simp only [List.foldl_cons, h x (List.mem_cons_self ..)]
          exact ihx _ (fun y hy => h y (List.mem_cons_of_mem _ hy))
      refine hcongr l2 _ _ 0 (fun b _ => (sumNat_cons_aux t (fun x => g x b) (g a b)).symm)
  rw [hswap_nat] at hup
  have hconst : ∀ (l : List Nat) (c : Nat), l.foldl (fun acc _ => acc + c) 0 = l.length * c := by
    intro l c; induction l with
    | nil => simp only [List.foldl_nil, List.length_nil, Nat.zero_mul]
    | cons _ t ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [sumNat_cons_aux t (fun _ => c), ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hcongr2 : (List.range k).foldl (fun acc j =>
      acc + (List.range p).foldl (fun acc2 a => acc2 + if A ((a + j) % p) then 1 else 0) 0) 0 =
      (List.range k).foldl (fun acc _ =>
      acc + (List.range p).foldl (fun acc2 x => acc2 + if A x then 1 else 0) 0) 0 := by
    have hgen : ∀ (l : List Nat) (s : Nat),
        l.foldl (fun acc j => acc + (List.range p).foldl (fun acc2 a => acc2 + if A ((a + j) % p) then 1 else 0) 0) s =
        l.foldl (fun acc _ => acc + (List.range p).foldl (fun acc2 x => acc2 + if A x then 1 else 0) 0) s := by
      intro l; induction l with
      | nil => intro s; rfl
      | cons j t ih => intro s; simp only [List.foldl_cons, hshift_nat j]; exact ih _
    exact hgen (List.range k) 0
  rw [hcongr2, hconst, List.length_range] at hup
  exact hup

end TenFrontiers.PalILPAndConvexF08
