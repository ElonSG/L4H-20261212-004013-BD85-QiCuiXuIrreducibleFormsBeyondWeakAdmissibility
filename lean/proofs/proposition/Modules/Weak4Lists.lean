import Weak4Core

namespace XuYan

def cellList (s : Finset SquareCell) : List SquareCell :=
  squareCells.filter (fun p => decide (p ∈ s))

theorem mem_squareCells (p : SquareCell) : p ∈ squareCells := by simp [squareCells]

theorem mem_cellList (s : Finset SquareCell) (p : SquareCell) : p ∈ cellList s ↔ p ∈ s := by
  simp [cellList, mem_squareCells]

theorem nodup_cellList (s : Finset SquareCell) : (cellList s).Nodup := by
  refine List.Nodup.filter _ ?_
  exact List.nodup_finRange _

theorem length_cellList (s : Finset SquareCell) : (cellList s).length = s.card := by
  rw [← List.toFinset_card_of_nodup (nodup_cellList s)]
  congr
  ext p
  exact List.mem_toFinset.trans (mem_cellList s p)

theorem c4Free_of_noFour {one : Finset SquareCell}
    (h : ∀ i k j l : Fin 4, i ≠ k → j ≠ l →
      ¬ (cell i j ∈ one ∧ cell i l ∈ one ∧ cell k j ∈ one ∧ cell k l ∈ one)) :
    c4Free (cellList one) = true := by
  simp only [c4Free, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not]
  intro i k
  by_cases hik : i.val < k.val
  · right
    intro j l
    by_cases hjl : j.val < l.val
    · right
      simpa [and_assoc, mem_cellList] using h i k j l (Fin.ne_of_val_ne (ne_of_lt hik))
        (Fin.ne_of_val_ne (ne_of_lt hjl))
    · exact Or.inl hjl
  · exact Or.inl hik

theorem length11From_of_success {one : Finset SquareCell} (h6 : 6 ≤ one.card)
    (h9 : one.card ≤ 9) (hmatch : s11ForOnes (cellList one) = true)
    (b : Fin 16)
    (hb : firstRow b = ((List.finRange 4).filter (fun j => decide (cell 0 j ∈ one))).map (cell 0)) :
    length11From b = true := by
  let tail := remainingRows.filter (fun p => decide (p ∈ one))
  have hl : firstRow b ++ tail = cellList one := by
    simp only [cellList, firstRowAndRest, List.filter_append, hb, tail]
    congr 1
    rw [List.filter_map]
    rfl
  have htail : List.Sublist tail remainingRows := List.filter_sublist
  have lh := congrArg List.length hl
  rw [List.length_append,length_cellList] at lh
  unfold length11From
  apply List.any_eq_true.mpr
  refine ⟨one.card-6, List.mem_range.mpr ?_, ?_⟩
  · omega
  · have hc : 6 + (one.card-6) - (firstRow b).length = tail.length := by omega
    rw [hc]
    exact chooseAny_of_sublist htail _ (hl ▸ hmatch)

end XuYan
