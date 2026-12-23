/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

TenFrontiers — Module 7b (F07 / M19 / S3):
7 CONSECUTIVE PALEY–SÁRKÖZY EXACT CLOSURES (373 ≤ p ≤ 433).
-/
import TenFrontiers.PaleyCoreF07
namespace TenFrontiers.ExactExtremalsF07
theorem paley_373_exact : (IsSqDiffFree 373 [0, 2, 182, 214, 216, 341, 349, 355] ∧ ([0, 2, 182, 214, 216, 341, 349, 355] : List Nat).length = 8) ∧ ∀ A, IsSqDiffFree 373 A → A.length ≤ 8 :=
  exact_sarkozy_of_check (g := 2) (by decide +kernel)

theorem paley_389_exact : (IsSqDiffFree 389 [0, 2, 14, 138, 191, 242, 273, 299, 381] ∧ ([0, 2, 14, 138, 191, 242, 273, 299, 381] : List Nat).length = 9) ∧ ∀ A, IsSqDiffFree 389 A → A.length ≤ 9 :=
  exact_sarkozy_of_check (g := 2) (by decide +kernel)

theorem paley_397_exact : (IsSqDiffFree 397 [0, 2, 8, 161, 222, 235, 296, 347, 392] ∧ ([0, 2, 8, 161, 222, 235, 296, 347, 392] : List Nat).length = 9) ∧ ∀ A, IsSqDiffFree 397 A → A.length ≤ 9 :=
  exact_sarkozy_of_check (g := 2) (by decide +kernel)

theorem paley_401_exact : (IsSqDiffFree 401 [0, 3, 62, 271, 330, 333, 336, 367, 398] ∧ ([0, 3, 62, 271, 330, 333, 336, 367, 398] : List Nat).length = 9) ∧ ∀ A, IsSqDiffFree 401 A → A.length ≤ 9 :=
  exact_sarkozy_of_check (g := 3) (by decide +kernel)

theorem paley_409_exact : (IsSqDiffFree 409 [0, 7, 104, 188, 226, 261, 305, 383, 402] ∧ ([0, 7, 104, 188, 226, 261, 305, 383, 402] : List Nat).length = 9) ∧ ∀ A, IsSqDiffFree 409 A → A.length ≤ 9 :=
  exact_sarkozy_of_check (g := 7) (by decide +kernel)

theorem paley_421_exact : (IsSqDiffFree 421 [0, 2, 164, 221, 262, 332, 350, 364, 382] ∧ ([0, 2, 164, 221, 262, 332, 350, 364, 382] : List Nat).length = 9) ∧ ∀ A, IsSqDiffFree 421 A → A.length ≤ 9 :=
  exact_sarkozy_of_check (g := 2) (by decide +kernel)

theorem paley_433_exact : (IsSqDiffFree 433 [0, 5, 15, 62, 92, 178, 255, 341, 371, 418, 428] ∧ ([0, 5, 15, 62, 92, 178, 255, 341, 371, 418, 428] : List Nat).length = 11) ∧ ∀ A, IsSqDiffFree 433 A → A.length ≤ 11 :=
  exact_sarkozy_of_check (g := 5) (by decide +kernel)


end TenFrontiers.ExactExtremalsF07
