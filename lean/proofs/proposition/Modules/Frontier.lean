import Target
import Encoded

theorem sixCertifiedPath (layers : ℕ → Array Nat)
    (hstart : sixEncode (wpVStart 6) ∈ (layers 0).toList)
    (hverified : ∀ t < 20, sixVerified t (layers t).toList (layers (t+1)) = true)
    (p : ℕ → PilePosition 6) (hp : pileRun 6 22 p) :
    ∀ t ≤ 20, ∃ Q : wpVector 6, sixEncode Q ∈ (layers t).toList ∧
      wpView Q.get = p t ∧ wpSorted Q.get := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨wpVStart 6,hstart,?_,?_⟩
    · rw [hp.1]
      funext i
      simp [wpView,wpVStart,wpStart,pileStart]
    · intro i
      simp [wpVStart,wpStart]
  | succ t ih =>
    intro ht
    obtain ⟨P,hP,hview,hsorted⟩ := ih (by omega)
    obtain ⟨i,hi,Q,hQ,hviewQ,hsortedQ⟩ := wpTightResult (p t) (p (t+1)) P hview hsorted
      (wbRunCard p hp t (by omega)) (hp.2.2 t (by omega)) (wbRun22Tight p hp t (by omega))
    refine ⟨Q,?_,hviewQ,hsortedQ⟩
    refine sixVerifiedSound t _ _ (hverified t (by omega)) P hP Q
      (sixNext_mem (by simpa using hi) hQ ?_)
    rw [sixCostEq,hviewQ]
    exact wbFutureBound p hp (t+1) (by omega)

theorem sixCertifiedMinimum (layers : ℕ → Array Nat)
    (hstart : sixEncode (wpVStart 6) ∈ (layers 0).toList)
    (hverified : ∀ t < 20, sixVerified t (layers t).toList (layers (t+1)) = true)
    (hfinal : (layers 20).toList = []) (hupper : pileSolvable 6 23) :
    pileReversalMoves 6 = 23 := by
  have hno : ¬ pileSolvable 6 22 := by
    rintro ⟨p,hp⟩
    obtain ⟨Q,hQ,_,_⟩ := sixCertifiedPath layers hstart hverified p hp 20 le_rfl
    rw [hfinal] at hQ
    simp at hQ
  change sInf {k : ℕ | pileSolvable 6 k} = 23
  apply le_antisymm (Nat.sInf_le hupper)
  have h := Nat.sInf_mem (s := {k : ℕ | pileSolvable 6 k}) ⟨23,hupper⟩
  have hbound := wbLowerBound 6 (by decide) _ h
  change 22 ≤ _ at hbound
  by_contra h'
  have eq : sInf {k : ℕ | pileSolvable 6 k} = 22 := by omega
  exact hno (eq ▸ h)
