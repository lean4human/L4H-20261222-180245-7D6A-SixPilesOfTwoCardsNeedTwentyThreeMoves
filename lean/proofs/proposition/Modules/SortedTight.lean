import Target
import Tight

def wpSorted {n : ℕ} (p : wpState n) : Prop := ∀ i, (p i).1 ≤ (p i).2

theorem wpSortedPair {n : ℕ} (a b c d : Fin n) (hab : a ≤ b) (hcd : c ≤ d)
    (h : ({a,b} : Multiset (Fin n)) = {c,d}) : a = c ∧ b = d := by
  have ha : a ∈ ({c,d} : Multiset (Fin n)) := by rw [← h]; simp
  have hb : b ∈ ({c,d} : Multiset (Fin n)) := by rw [← h]; simp
  have hc : c ∈ ({a,b} : Multiset (Fin n)) := by rw [h]; simp
  have hd : d ∈ ({a,b} : Multiset (Fin n)) := by rw [h]; simp
  simp at ha hb hc hd
  have e : a = c := by rcases ha with e|e <;> rcases hc with e'|e' <;> omega
  subst c
  have hh : a ::ₘ ({b} : Multiset (Fin n)) = a ::ₘ ({d} : Multiset (Fin n)) := h
  simpa [Multiset.cons_inj_right] using hh

theorem wpSortedInjective {n : ℕ} (p q : wpState n) (hp : wpSorted p) (hq : wpSorted q)
    (h : wpView p = wpView q) : p = q := by
  funext i
  have h' := congrFun h i
  obtain ⟨h₁,h₂⟩ := wpSortedPair _ _ _ _ (hp i) (hq i) h'
  exact Prod.ext h₁ h₂

def wpTight {n : ℕ} (p : wpVector n) (i : ℕ) : Option (wpVector n) :=
  if hi : i < n then
    if hj : i+1 < n then
      let a := p[i]
      let b := p[i+1]
      if a.1 < b.2 ∧ a.1 ≤ b.1 ∧ a.2 ≤ b.2 then wpVStep p i else none
    else none
  else none

theorem wpTightResult {n : ℕ} (p q : PilePosition n) (P : wpVector n)
    (hview : wpView P.get = p) (hSorted : wpSorted P.get)
    (hs : ∀ i, (p i).card = 2) (hm : pileMove n p q)
    (ht : wbPot p - wbPot q + ∑ i, wbEvent p q i = 6) :
    ∃ i < n-1, ∃ Q : wpVector n, wpTight P i = some Q ∧
      wpView Q.get = q ∧ wpSorted Q.get := by
  obtain ⟨i,j,x,y,z,w,hij,hxy,hxz,hzy,hxw,hwy,hpi,hpj,hqi,hqj,ho⟩ :=
    wbTightSpec p q hs hm ht
  have hpi' : wpView P.get i = {x,z} := by rw [hview,hpi]
  have hpj' : wpView P.get j = {w,y} := by rw [hview,hpj]
  obtain ⟨h₁,h₂⟩ := wpSortedPair _ _ _ _ (hSorted i) hxz hpi'
  obtain ⟨h₃,h₄⟩ := wpSortedPair _ _ _ _ (hSorted j) hwy hpj'
  let a : ℕ := i
  have ha : a < n := i.isLt
  have hb : a+1 < n := by have := j.isLt; omega
  have hj : (⟨a+1,hb⟩ : Fin n) = j := by exact Fin.ext hij.symm
  have hi : (⟨a,ha⟩ : Fin n) = i := rfl
  let Q := (P.set a (z,y) ha).set (a+1) (x,w) hb
  refine ⟨a,by omega,Q,?_,?_,?_⟩
  · unfold wpTight wpVStep
    rw [dite_eq_left ha,dite_eq_left hb]
    have e₁ : P[a].1 = x := h₁
    have e₂ : P[a].2 = z := h₂
    have e₃ : P[a+1].1 = w := by
      change (P.get ⟨a+1,hb⟩).1 = w
      rw [hj,h₃]
    have e₄ : P[a+1].2 = y := by
      change (P.get ⟨a+1,hb⟩).2 = y
      rw [hj,h₄]
    dsimp
    simp [ha,hb,e₁,e₂,e₃,e₄,hxy,hxy.ne,hxw,hzy,Q]
  · funext k
    by_cases hki : k = i
    · subst k
      rw [hqi]
      simp [wpView,Q,Vector.get_eq_getElem,a]
    by_cases hkj : k = j
    · subst k
      rw [hqj]
      simp [wpView,Q,Vector.get_eq_getElem,show a+1=j.val by omega]
    have h₁' : a ≠ k.val := fun h => hki (Fin.ext h.symm)
    have h₂' : a+1 ≠ k.val := fun h => hkj (Fin.ext (by omega))
    rw [ho k hki hkj,← hview]
    simp [wpView,Q,Vector.get_eq_getElem,h₁',h₂']
  · intro k
    by_cases hki : k = i
    · subst k
      simp [Q,Vector.get_eq_getElem,a,hzy]
    by_cases hkj : k = j
    · subst k
      simp [Q,Vector.get_eq_getElem,show a+1=j.val by omega,hxw]
    have h₁' : a ≠ k.val := fun h => hki (Fin.ext h.symm)
    have h₂' : a+1 ≠ k.val := fun h => hkj (Fin.ext (by omega))
    have hk := hSorted k
    simpa [Q,Vector.get_eq_getElem,h₁',h₂'] using hk
