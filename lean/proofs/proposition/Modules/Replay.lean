import Target

abbrev wpState (n : ℕ) := Fin n → Fin n × Fin n

def wpStart (n : ℕ) : wpState n := fun i => (i,i)
def wpGoal (n : ℕ) : wpState n := fun i => (i.rev,i.rev)

def wpView {n : ℕ} (p : wpState n) : PilePosition n :=
  fun i => {(p i).1,(p i).2}

def wpSwap {n : ℕ} (p : wpState n) (i j : Fin n) : wpState n :=
  Function.update (Function.update p i
    (min (p i).2 (p j).2, max (p i).2 (p j).2)) j
    (min (p i).1 (p j).1, max (p i).1 (p j).1)

def wpStep {n : ℕ} (p : wpState n) (i : ℕ) : Option (wpState n) :=
  if h : i+1 < n then
    let a : Fin n := ⟨i,by omega⟩
    let b : Fin n := ⟨i+1,h⟩
    if (p a).1 ≠ (p b).2 then some (wpSwap p a b) else none
  else none

theorem wpPair {n : ℕ} (a b : Fin n) :
    ({min a b,max a b} : Multiset (Fin n)) = {a,b} := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,Multiset.pair_comm]

theorem wpStepSound {n : ℕ} (p q : wpState n) (i : ℕ)
    (h : wpStep p i = some q) : pileMove n (wpView p) (wpView q) := by
  unfold wpStep at h
  split at h
  next hi =>
    let a : Fin n := ⟨i,by omega⟩
    let b : Fin n := ⟨i+1,hi⟩
    change (if (p a).1 ≠ (p b).2 then some (wpSwap p a b) else none) = some q at h
    split at h
    next hne =>
      obtain rfl := Option.some.inj h
      have hab : a ≠ b := by intro e; have e' := congrArg Fin.val e; simp [a,b] at e'
      refine ⟨a,b,rfl,(p a).1,?_,(p b).2,?_,hne,?_⟩
      · change (p a).1 ∈ (p a).1 ::ₘ {(p a).2}; simp
      · change (p b).2 ∈ (p b).1 ::ₘ {(p b).2}; simp
      · funext k
        by_cases ha : k=a
        · subst k
          simp [wpView,wpSwap,Function.update_of_ne hab,Multiset.erase_cons_head]
          change ({min (p a).2 (p b).2,max (p a).2 (p b).2} : Multiset (Fin n)) = {(p b).2,(p a).2}
          rw [wpPair,Multiset.pair_comm]
        by_cases hb : k=b
        · subst k
          simp [wpView,wpSwap]
          change ({min (p a).1 (p b).1,max (p a).1 (p b).1} : Multiset (Fin n)) =
            (p a).1 ::ₘ ({(p b).1,(p b).2} : Multiset (Fin n)).erase (p b).2
          rw [wpPair,Multiset.pair_comm (p b).1 (p b).2]
          change {(p a).1,(p b).1} = (p a).1 ::ₘ ((p b).2 ::ₘ {(p b).1}).erase (p b).2
          rw [Multiset.erase_cons_head]
          rfl
        simp [wpView,wpSwap,Function.update_of_ne ha,Function.update_of_ne hb]
    next => contradiction
  next => contradiction

def wpTrace {n : ℕ} (p : wpState n) (moves : List ℕ) : Option (wpState n) :=
  match moves with
  | [] => some p
  | i :: rest => (wpStep p i).bind fun q => wpTrace q rest

theorem wpTraceSound {n : ℕ} (p q : wpState n) (moves : List ℕ)
    (h : wpTrace p moves = some q) :
    ∃ run : ℕ → PilePosition n, run 0 = wpView p ∧ run moves.length = wpView q ∧
      ∀ t < moves.length, pileMove n (run t) (run (t+1)) := by
  induction moves generalizing p with
  | nil =>
    have h' : p = q := Option.some.inj h
    subst q
    exact ⟨fun _ => wpView p, rfl, rfl, by simp⟩
  | cons i moves ih =>
    obtain ⟨r,hr,hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨run,hstart,hgoal,hstep⟩ := ih r hrest
    refine ⟨fun t => match t with | 0 => wpView p | t+1 => run t, rfl, ?_, ?_⟩
    · exact hgoal
    · intro t ht
      cases t with
      | zero =>
        change pileMove n (wpView p) (run 0)
        rw [hstart]
        exact wpStepSound p r i hr
      | succ t =>
        change pileMove n (run t) (run (t+1))
        exact hstep t (by simp at ht; omega)

theorem wpSolvable {n : ℕ} (moves : List ℕ) (h : wpTrace (wpStart n) moves = some (wpGoal n)) :
    pileSolvable n moves.length := by
  obtain ⟨p,hs,hg,hm⟩ := wpTraceSound _ _ _ h
  exact ⟨p,hs,hg,hm⟩
