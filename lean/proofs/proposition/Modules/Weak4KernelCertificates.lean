import Weak4Search

namespace XuYan

def canonicalMask (b : Fin 16) : Prop := b = 3 ∨ b = 7 ∨ b = 15

private theorem length11From_3 : length11From 3 = false := by decide +kernel
private theorem length11From_7 : length11From 7 = false := by decide +kernel
private theorem length11From_15 : length11From 15 = false := by decide +kernel

theorem no_length_eleven (b : Fin 16) (h : canonicalMask b) : length11From b = false := by
  rcases h with rfl|rfl|rfl
  · exact length11From_3
  · exact length11From_7
  · exact length11From_15

end XuYan
