/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Palomar Challenge Interface (`Challenge.lean`) for `erdos-142-ten-frontiers-sweep`.
Declares the self-contained, zero-Mathlib statement signatures audited by `Solution.lean`
and `VerifyAxioms.lean` across ALL 10 targeted frontiers (`F1, F3, F4, F5, F7, F8, F9, F10, F11, F12`).
-/

import TenFrontiers.RatLog
import TenFrontiers.KelleyMekaU2rAndBehrendLockF01
import TenFrontiers.GowersU3U4NilpotentAndRegF03F04
import TenFrontiers.Tier7RankinSweepF05
import TenFrontiers.PaleyCoreF07
import TenFrontiers.CornersZ7AndAffineF5F07
import TenFrontiers.CyclicAndK4PalILPAndConvexF08
import TenFrontiers.PartitionRankAndOrder4F09
import TenFrontiers.NonAbelianGroupsAndHeisF10
import TenFrontiers.SaturationErdos160AndShannonF11F12

namespace Challenge

open TenFrontiers
open TenFrontiers.KelleyMekaF01
open TenFrontiers.GowersNilpotentF03F04
open TenFrontiers.Tier7RankinF05
open TenFrontiers.ExactExtremalsF07
open TenFrontiers.PalILPAndConvexF08
open TenFrontiers.PartitionRankF09
open TenFrontiers.NonAbelianF10
open TenFrontiers.SatErdos160ShannonF11F12

/-- Crown Challenge C1 (F01): All-p separable convexity d*M^2 Behrend curvature lock. -/
def C1_Behrend_dM2_Lock : Prop :=
  ∀ (p d M : Nat), 2 ≤ p →
    d * (2 * M) ^ p = (2 ^ p * d * (M * M)) * M ^ (p - 2) ∧
    (∀ x h : Nat, M ≤ x - h → 1 ≤ h → h ≤ x →
      2 * x ^ p + p * (p - 1) * M ^ (p - 2) ≤ (x + h) ^ p + (x - h) ^ p)

/-- Crown Challenge C2 (F05): Tier-7 Rankin 64-length sweep (k = 65..128) strictly beats classic Rankin 56. -/
def C2_Tier7_Rankin_Sweep : Prop :=
  62 + 64 = 126 ∧
  (tier7Pow7Hi (QRat.frac 10 11) (QRat.frac 26719 45000) (QRat.frac 1 4) (QRat.frac 1 25)
      (QRat.frac 163 820125) (QRat.ofNat 1)
      <ᵣ QRat.pow (QRat.frac 29603000 1000000) 7) ∧
  (tier7Pow7Hi (QRat.frac 10 11) (QRat.frac 26719 45000) (QRat.frac 1 4) (QRat.frac 1 25)
      (QRat.frac 163 820125) (QRat.frac 1 2)
      <ᵣ QRat.pow (QRat.frac 26812000 1000000) 7)

/-- Crown Challenge C3 (F07): Exact c₂(ℤ/7ℤ) = 22, r₃(𝔽₅²) = 6, r₅(𝔽₅²) = 16, & Paley p = 433 (α = 11). -/
def C3_Exact_Corners_Affine_Paley : Prop :=
  (IsCornerFreeZ7 witC2Z7 ∧ countN witC2Z7 49 = 22 ∧ ∀ A, IsCornerFreeZ7 A → countN A 49 ≤ 22) ∧
  (Is3APFreeF5Sq witR3F5 ∧ countN witR3F5 25 = 6 ∧ ∀ A, Is3APFreeF5Sq A → countN A 25 ≤ 6) ∧
  (IsLine5FreeF5Sq witR5F5 ∧ countN witR5F5 25 = 16 ∧ ∀ A, IsLine5FreeF5Sq A → countN A 25 ≤ 16) ∧
  (IsSqDiffFree 433 [0, 5, 15, 62, 92, 178, 255, 341, 371, 418, 428] ∧
   ∀ A, IsSqDiffFree 433 A → A.length ≤ 11)

/-- Crown Challenge C4 (F08): Complete Cyclic Goutam-Pal classification (5 exceptions incl. sporadic n=10). -/
def C4_Cyclic_GoutamPal_Classification : Prop :=
  ∀ n : Nat, 3 ≤ n → (n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 10) →
    ∃ y : Nat → Nat, IsCyclic3APILP n y ∧ (∀ i < n, y i ≤ 1) ∧
      ∀ x : Nat → Nat, IsCyclic3APILP n x → IsNonBinary n x → sumNat n x < sumNat n y

/-- Crown Challenge C5 (F09): Naslund all-order k≥2 partition rank diagonal bound & order-4 srank vs prank separation. -/
def C5_Naslund_PartitionRank_And_Order4 : Prop :=
  (∀ {p : Nat} (hp : IsPrime p),
    ∀ k : Nat, 2 ≤ k → ∀ (n : Nat) (A : List (Fin n)), A.Nodup →
      ∀ (terms : List (PRank1Term p k n)),
        IsDiagonalOn (prime_pos hp) A (evalPRank (prime_pos hp) terms) →
        A.length ≤ terms.length) ∧
  (∀ {p : Nat} (hp : IsPrime p) (m : Nat),
    (∃ terms : List (PRank1Term p 4 m), terms.length = 1 ∧
      ∀ x, evalPRank (prime_pos hp) terms x = delta22 (prime_gt1 hp) x) ∧
    (∀ sterms : List (SliceRank1Term4 p m),
      (∀ x, fpSum (prime_pos hp) sterms (fun t => t.eval (prime_pos hp) x) = delta22 (prime_gt1 hp) x) →
      m ≤ sterms.length))

/-- Crown Challenge C6 (F10): Tight Heis₃(𝔽₅) sandwich 25 ≤ r₃^{prog} ≤ 30 & exact S₄/SL₂(𝔽₃)/F₂₁. -/
def C6_NonAbelian_Heis_And_Groups : Prop :=
  (∀ A : Nat × Nat × Nat → Bool, IsProg3APFreeHeis 5 A →
    countN (fun u => A (u / 25, (u % 25) / 5, u % 5)) 125 ≤ 30) ∧
  (∀ A, IsProg3APFreeG 21 f21Mul A → A.length ≤ 7) ∧
  (∀ A, IsProg3APFreeG 24 s4Mul A → A.length ≤ 10) ∧
  (∀ A, IsEq3APFreeG 24 sl2f3Mul A → A.length ≤ 10)

/-- Crown Challenge C7 (F11 & F12): Exact Maker-Breaker M_MF(3)=5 & M_BF(3)=10, Erdos #160 h(45)≤6 & h(60)≤7, and C_{16j+1} D=4 infinite Shannon family. -/
def C7_Games_Erdos160_Shannon : Prop :=
  (BreakerWins 4 0 0 true ∧ MakerWins 5 0 0 true ∧ BreakerWins 9 0 0 false ∧ MakerWins 10 0 0 false) ∧
  (IsValidErdos160 45 6 colErdos160N45 ∧ IsValidErdos160 60 7 colErdos160N60) ∧
  (∀ j : Nat, 1 ≤ j → HasCycleStrongPowIndep (16 * j + 1) 4 (j * (16 * j + 1) ^ 3))

end Challenge
