import Target
import SortedTight

def wbGoalEvents {n : ℕ} (p : PilePosition n) (i : Fin n) : ℤ :=
  if wbHom (p i) = 0 then 1 else if p i = pileGoal n i then 0 else 2

theorem wbPileFixedOn {n k : ℕ} (p : ℕ → PilePosition n) (hp : pileRun n k p)
    (i : Fin n) (s : ℕ) (hh : ∀ t ≤ k, s ≤ t → wbHom (p t i) ≠ 0) :
    ∀ t ≤ k, s ≤ t → p t i = p s i := by
  intro t
  induction t with
  | zero =>
    intro _ hs
    have e : s = 0 := by omega
    rw [e]
  | succ t ih =>
    intro ht hst
    by_cases h : s = t+1
    · subst s; rfl
    obtain ⟨a,b,x,y,z,w,hab,hxy,hpa,hpb,hqa,hqb,ho⟩ :=
      wbMoveRep _ _ (wbRunCard p hp t (by omega)) (hp.2.2 t (by omega))
    by_cases ha : i = a
    · subst i
      have hx := hh t (by omega) (by omega)
      have hy := hh (t+1) ht hst
      rw [hpa,wbHom_two] at hx
      rw [hqa,wbHom_two] at hy
      by_cases he : x = z
      · have he' : y ≠ z := fun h => hxy (he.trans h.symm)
        simp [he'] at hy
      · simp [he] at hx
    by_cases hb : i = b
    · subst i
      have hx := hh t (by omega) (by omega)
      have hy := hh (t+1) ht hst
      rw [hpb,wbHom_two] at hx
      rw [hqb,wbHom_two] at hy
      by_cases he : y = w
      · have he' : x ≠ w := fun h => hxy (h.trans he.symm)
        simp [he'] at hy
      · simp [he] at hx
    rw [ho i ha hb, ih (by omega) (by omega)]

theorem wbHomCases {n : ℕ} (p : Multiset (Fin n)) :
    wbHom p = 0 ∨ wbHom p = 1 := by
  unfold wbHom
  split <;> simp

theorem wbGoalEventBound {n k : ℕ} (p : ℕ → PilePosition n) (hp : pileRun n k p)
    (i : Fin n) (s : ℕ) (hs : s ≤ k) :
    wbGoalEvents (p s) i ≤ ∑ j ∈ Finset.range (k-s), wbEvent (p (s+j)) (p (s+j+1)) i := by
  have hg : wbHom (p k i) = 1 := by
    rw [hp.2.1]
    change wbHom {i.rev,i.rev} = 1
    rw [wbHom_two,ite_eq_left rfl]
  unfold wbGoalEvents
  split
  next h =>
    have e := wbEventTriangle p i s (k-s)
    rw [Nat.add_sub_of_le hs,hg,h] at e
    norm_num at e
    exact e
  next h =>
    split
    next _ =>
      exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    next hn =>
      have ho : wbHom (p s i) = 1 := (wbHomCases (p s i)).resolve_left h
      have hex : ∃ t ≤ k, s ≤ t ∧ wbHom (p t i) = 0 := by
        by_contra! hc
        exact hn ((wbPileFixedOn p hp i s hc k le_rfl hs).symm.trans (congrFun hp.2.1 i))
      obtain ⟨t,ht,hst,hh⟩ := hex
      have h₁ := wbEventTriangle p i s (t-s)
      have h₂ := wbEventTriangle p i t (k-t)
      rw [Nat.add_sub_of_le hst,hh,ho] at h₁
      rw [Nat.add_sub_of_le ht,hg,hh] at h₂
      norm_num at h₁ h₂
      have he : k-s = (t-s)+(k-t) := by omega
      have he' : s+(t-s) = t := Nat.add_sub_of_le hst
      rw [he,Finset.sum_range_add]
      have e (j : ℕ) : s + (t-s+j) = t+j := by omega
      simp_rw [e]
      omega

theorem wbFutureBound {n k : ℕ} (p : ℕ → PilePosition n) (hp : pileRun n k p) (s : ℕ) (hs : s ≤ k) :
    wbPot (p s) - wbPot (pileGoal n) + ∑ i, wbGoalEvents (p s) i ≤ 6 * ((k-s : ℕ) : ℤ) := by
  have hsum : ∀ t ≤ k-s, wbPot (p s) - wbPot (p (s+t)) +
      (∑ j ∈ Finset.range t, ∑ i, wbEvent (p (s+j)) (p (s+j+1)) i) ≤ 6 * (t : ℤ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      have h₁ := ih (by omega)
      have h₂ := wbStep (p (s+t)) (p (s+t+1)) (wbRunCard p hp _ (by omega)) (hp.2.2 _ (by omega))
      rw [Finset.sum_range_succ, ← Nat.add_assoc]
      push_cast
      linarith only [h₁,h₂]
  have h := hsum (k-s) le_rfl
  rw [Nat.add_sub_of_le hs,hp.2.1] at h
  have hc : (∑ i, wbGoalEvents (p s) i) ≤ ∑ j ∈ Finset.range (k-s), ∑ i, wbEvent (p (s+j)) (p (s+j+1)) i := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun i _ => wbGoalEventBound p hp i s hs)
  linarith
