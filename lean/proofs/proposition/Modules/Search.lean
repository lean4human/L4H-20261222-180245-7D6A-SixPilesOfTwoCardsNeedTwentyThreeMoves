import Target
import Future

def sixCost (p : wpVector 6) : ℤ :=
    (∑ i : Fin 6, ∑ j : Fin 6,
      if i < j then
        wbSign (p.get i).1 (p.get j).1 + wbSign (p.get i).1 (p.get j).2 +
        wbSign (p.get i).2 (p.get j).1 + wbSign (p.get i).2 (p.get j).2 else 0) + 60 +
    ∑ i : Fin 6,
      if (p.get i).1 = (p.get i).2 then (if (p.get i).1 = i.rev then 0 else 2) else 1

theorem sixCostEq (p : wpVector 6) :
    sixCost p = wbPot (wpView p.get) - wbPot (pileGoal 6) + ∑ i, wbGoalEvents (wpView p.get) i := by
  have hp : wbPot (pileGoal 6) = -60 := by decide
  unfold sixCost
  rw [hp]
  change _ + 60 + _ = wbPot (wpView p.get) + 60 + _
  congr 1
  · congr 1
    unfold wbPot wbTerm
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j
    · rw [ite_eq_left h,ite_eq_left h]
      symm
      exact wbPair_two _ _ _ _
    · simp [h]
  · apply Finset.sum_congr rfl
    intro i _
    unfold wbGoalEvents
    have eh : wpView p.get i = {(p.get i).1,(p.get i).2} := rfl
    rw [eh,wbHom_two]
    change _ = if (if (p.get i).1 = (p.get i).2 then (1 : ℤ) else 0) = 0 then 1
      else if ({(p.get i).1,(p.get i).2} : Multiset (Fin 6)) = {i.rev,i.rev} then 0 else 2
    rcases p.get i with ⟨a,b⟩
    dsimp
    by_cases e : a=b
    · subst b
      have hh : ({a,a} : Multiset (Fin 6)) = {i.rev,i.rev} ↔ a=i.rev := by
        constructor
        · intro h
          exact (wpSortedPair _ _ _ _ le_rfl le_rfl h).1
        · intro h
          rw [h]
      by_cases ha : a = i.rev
      · have he' := hh.mpr ha
        simp [ha]
      · have he' : a ::ₘ ({a} : Multiset (Fin 6)) ≠ i.rev ::ₘ {i.rev} := fun h => ha (hh.mp h)
        simp [ha,he']
    · simp [e]

def sixNext (p : wpVector 6) (remaining : ℕ) : List (wpVector 6) :=
  (List.range 5).filterMap fun i =>
    (wpTight p i).bind fun q => if sixCost q ≤ 6 * (remaining : ℤ) then some q else none

theorem sixNext_mem {p q : wpVector 6} {remaining i : ℕ}
    (hi : i < 5) (h : wpTight p i = some q)
    (hc : sixCost q ≤ 6 * (remaining : ℤ)) :
    q ∈ sixNext p remaining := by
  apply List.mem_filterMap.mpr
  exact ⟨i,List.mem_range.mpr hi,by simp [h,hc]⟩
