import Mathlib

def wishpool_target_prop : Prop :=
  let isNullspaceMatrix := fun (side : ℕ) (a : Matrix (Fin side) (Fin side) (ZMod 2)) =>
    a ≠ 0 ∧
      ∀ i j : Fin side,
        Finset.sum (Finset.univ : Finset (Fin side)) (fun r =>
          Finset.sum (Finset.univ : Finset (Fin side)) (fun c =>
            if (r = i ∧ (c = j ∨ c.val + 1 = j.val ∨ j.val + 1 = c.val)) ∨
               (c = j ∧ (r.val + 1 = i.val ∨ i.val + 1 = r.val))
            then a r c
            else 0)) = 0
  let hasNullspaceMatrix := fun (n : ℕ) =>
    ∃ a : Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod 2), isNullspaceMatrix (n - 1) a
  let hasCompositeNullspaceMatrix := fun (n : ℕ) =>
    ∃ a : Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod 2),
      isNullspaceMatrix (n - 1) a ∧
        ((∃ i : Fin (n - 1), ∀ j : Fin (n - 1), a i j = 0) ∨
         (∃ j : Fin (n - 1), ∀ i : Fin (n - 1), a i j = 0))
  let isNullspacePrime := fun (n : ℕ) =>
    0 < n ∧ hasNullspaceMatrix n ∧
      ∀ m : ℕ, 0 < m → m < n → m ∣ n → ¬ hasNullspaceMatrix m
  let isSuperNullspacePrime := fun (n : ℕ) =>
    0 < n ∧ hasNullspaceMatrix n ∧ ¬ hasCompositeNullspaceMatrix n
  Set.Infinite { n : ℕ | isNullspacePrime n ∧ ¬ isSuperNullspacePrime n }
