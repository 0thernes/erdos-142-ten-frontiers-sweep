/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

TenFrontiers — Module 7a (F07 / M19 / S3):
9 CONSECUTIVE PALEY–SÁRKÖZY EXACT CLOSURES (269 ≤ p ≤ 353).
-/
import TenFrontiers.PaleyCoreF07
namespace TenFrontiers.ExactExtremalsF07
theorem paley_269_exact : (IsSqDiffFree 269 [0, 2, 19, 114, 147, 242, 259, 261] ∧ ([0, 2, 19, 114, 147, 242, 259, 261] : List Nat).length = 8) ∧ ∀ A, IsSqDiffFree 269 A → A.length ≤ 8 :=
  exact_sarkozy_of_check (g := 2) (by decide +kernel)

theorem paley_277_exact : (IsSqDiffFree 277 [0, 2, 168, 170, 176, 221, 226, 271] ∧ ([0, 2, 168, 170, 176, 221, 226, 271] : List Nat).length = 8) ∧ ∀ A, IsSqDiffFree 277 A → A.length ≤ 8 :=
  exact_sarkozy_of_check (g := 2) (by decide +kernel)

theorem paley_281_exact : (IsSqDiffFree 281 [0, 3, 107, 189, 237, 240, 278] ∧ ([0, 3, 107, 189, 237, 240, 278] : List Nat).length = 7) ∧ ∀ A, IsSqDiffFree 281 A → A.length ≤ 7 :=
  exact_sarkozy_of_check (g := 3) (by decide +kernel)

theorem paley_293_exact : (IsSqDiffFree 293 [0, 2, 182, 185, 187, 261, 288, 290] ∧ ([0, 2, 182, 185, 187, 261, 288, 290] : List Nat).length = 8) ∧ ∀ A, IsSqDiffFree 293 A → A.length ≤ 8 :=
  exact_sarkozy_of_check (g := 2) (by decide +kernel)

theorem paley_313_exact : (IsSqDiffFree 313 [0, 5, 123, 138, 212, 258, 272, 303] ∧ ([0, 5, 123, 138, 212, 258, 272, 303] : List Nat).length = 8) ∧ ∀ A, IsSqDiffFree 313 A → A.length ≤ 8 :=
  exact_sarkozy_of_check (g := 5) (by decide +kernel)

theorem paley_317_exact : (IsSqDiffFree 317 [0, 2, 88, 109, 129, 231, 243, 272, 299] ∧ ([0, 2, 88, 109, 129, 231, 243, 272, 299] : List Nat).length = 9) ∧ ∀ A, IsSqDiffFree 317 A → A.length ≤ 9 :=
  exact_sarkozy_of_check (g := 2) (by decide +kernel)

theorem paley_337_exact : (IsSqDiffFree 337 [0, 5, 218, 223, 240, 269, 280, 291, 320] ∧ ([0, 5, 218, 223, 240, 269, 280, 291, 320] : List Nat).length = 9) ∧ ∀ A, IsSqDiffFree 337 A → A.length ≤ 9 :=
  exact_sarkozy_of_check (g := 5) (by decide +kernel)

theorem paley_349_exact : (IsSqDiffFree 349 [0, 2, 103, 165, 175, 237, 277, 311, 321] ∧ ([0, 2, 103, 165, 175, 237, 277, 311, 321] : List Nat).length = 9) ∧ ∀ A, IsSqDiffFree 349 A → A.length ≤ 9 :=
  exact_sarkozy_of_check (g := 2) (by decide +kernel)

theorem paley_353_exact : (IsSqDiffFree 353 [0, 3, 106, 211, 224, 238, 248, 301, 325] ∧ ([0, 3, 106, 211, 224, 238, 248, 301, 325] : List Nat).length = 9) ∧ ∀ A, IsSqDiffFree 353 A → A.length ≤ 9 :=
  exact_sarkozy_of_check (g := 3) (by decide +kernel)


end TenFrontiers.ExactExtremalsF07
