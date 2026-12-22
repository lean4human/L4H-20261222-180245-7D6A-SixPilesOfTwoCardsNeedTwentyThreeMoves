import Target
import Replay

abbrev wpVector (n : ℕ) := Vector (Fin n × Fin n) n

def wpVStart (n : ℕ) : wpVector n := Vector.ofFn (wpStart n)
def wpVGoal (n : ℕ) : wpVector n := Vector.ofFn (wpGoal n)

def wpVStep {n : ℕ} (p : wpVector n) (i : ℕ) : Option (wpVector n) :=
  if hi : i < n then
    if hj : i+1 < n then
      let a := p[i]
      let b := p[i+1]
      if a.1 ≠ b.2 then
        some ((p.set i (min a.2 b.2,max a.2 b.2) hi).set (i+1) (min a.1 b.1,max a.1 b.1) hj)
      else none
    else none
  else none

def wpVTrace {n : ℕ} (p : wpVector n) (moves : List ℕ) : Option (wpVector n) :=
  match moves with
  | [] => some p
  | i :: rest => (wpVStep p i).bind fun q => wpVTrace q rest

theorem wpVectorStep {n : ℕ} (p q : wpVector n) (i : ℕ)
    (h : wpVStep p i = some q) : wpStep p.get i = some q.get := by
  unfold wpVStep at h
  split at h
  next hi =>
    split at h
    next hj =>
      dsimp at h
      split at h
      next hne =>
        obtain rfl := Option.some.inj h
        unfold wpStep
        rw [dite_eq_left hj]
        have heq : (p.get ⟨i,by omega⟩).1 ≠ (p.get ⟨i+1,hj⟩).2 := hne
        rw [ite_eq_left heq]
        congr 1
        funext k
        have hk := k.isLt
        simp only [wpSwap,Vector.get_eq_getElem,Vector.getElem_set]
        by_cases hjk : i+1 = k.val
        · have hk' : k = ⟨i+1,hj⟩ := Fin.ext hjk.symm
          subst k
          simp
        by_cases hik : i = k.val
        · have hk' : k = ⟨i,hi⟩ := Fin.ext hik.symm
          subst k
          simp
        have hki : k ≠ ⟨i,hi⟩ := fun e => hik (congrArg Fin.val e).symm
        have hkj : k ≠ ⟨i+1,hj⟩ := fun e => hjk (congrArg Fin.val e).symm
        simp [hjk,hik,Function.update_of_ne hki,Function.update_of_ne hkj]
        exact Vector.get_eq_getElem p k
      next => contradiction
    next => contradiction
  next => contradiction

theorem wpVTraceSound {n : ℕ} (p q : wpVector n) (moves : List ℕ)
    (h : wpVTrace p moves = some q) : wpTrace p.get moves = some q.get := by
  induction moves generalizing p with
  | nil =>
    have e := Option.some.inj h
    subst q
    rfl
  | cons i moves ih =>
    obtain ⟨r,hr,hrest⟩ := Option.bind_eq_some_iff.mp h
    rw [wpTrace,wpVectorStep _ _ _ hr]
    exact ih r hrest

theorem wpVSolvable {n : ℕ} (moves : List ℕ)
    (h : wpVTrace (wpVStart n) moves = some (wpVGoal n)) :
    pileSolvable n moves.length := by
  apply wpSolvable
  have hstart : (wpVStart n).get = wpStart n := by
    funext i
    simp [wpVStart,wpStart,Vector.get_ofFn]
  have hgoal : (wpVGoal n).get = wpGoal n := by
    funext i
    simp [wpVGoal,wpGoal,Vector.get_ofFn]
  simpa [hstart,hgoal] using wpVTraceSound _ _ _ h

theorem wpVAppend {n : ℕ} (p q r : wpVector n) (a b : List ℕ)
    (ha : wpVTrace p a = some q) (hb : wpVTrace q b = some r) :
    wpVTrace p (a ++ b) = some r := by
  induction a generalizing p with
  | nil =>
    obtain rfl := Option.some.inj ha
    exact hb
  | cons i a ih =>
    obtain ⟨s,hs,ht⟩ := Option.bind_eq_some_iff.mp ha
    rw [List.cons_append,wpVTrace,hs]
    exact ih s ht
