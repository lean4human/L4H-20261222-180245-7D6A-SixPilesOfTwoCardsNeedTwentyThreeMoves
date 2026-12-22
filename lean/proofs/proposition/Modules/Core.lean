import Target

def wbSign {n : ℕ} (a b : Fin n) : ℤ :=
  if a < b then 1 else if a = b then 0 else -1

def wbPair {n : ℕ} (s t : Multiset (Fin n)) : ℤ :=
  (s.map fun a => (t.map fun b => wbSign a b).sum).sum

def wbTerm {n : ℕ} (p : PilePosition n) (a b : Fin n) : ℤ :=
  if a < b then wbPair (p a) (p b) else 0

def wbPot {n : ℕ} (p : PilePosition n) : ℤ :=
  ∑ a, ∑ b, wbTerm p a b

def wbHom {n : ℕ} (s : Multiset (Fin n)) : ℤ :=
  if ∃ a : Fin n, s = {a,a} then 1 else 0

def wbEvent {n : ℕ} (p q : PilePosition n) (i : Fin n) : ℤ :=
  |wbHom (q i) - wbHom (p i)|

theorem wbPair_add_left {n : ℕ} (a b c : Multiset (Fin n)) :
    wbPair (a+b) c = wbPair a c + wbPair b c := by
  simp [wbPair, Multiset.map_add]

theorem wbPair_add_right {n : ℕ} (a b c : Multiset (Fin n)) :
    wbPair a (b+c) = wbPair a b + wbPair a c := by
  simp only [wbPair, Multiset.map_add, Multiset.sum_add]
  exact Multiset.sum_map_add

theorem wbPair_two {n : ℕ} (a b c d : Fin n) :
    wbPair ({a,b} : Multiset (Fin n)) {c,d} =
        wbSign a c + wbSign a d + wbSign b c + wbSign b d := by
  simp [wbPair]
  ring

theorem wbHom_two {n : ℕ} (a b : Fin n) :
    wbHom ({a,b} : Multiset (Fin n)) = if a=b then 1 else 0 := by
  classical
  unfold wbHom
  split_ifs with h e e
  · rfl
  · obtain ⟨x,hx⟩ := h
    have ha : a ∈ ({x,x} : Multiset (Fin n)) := by rw [← hx]; simp
    have hb : b ∈ ({x,x} : Multiset (Fin n)) := by rw [← hx]; simp
    simp at ha hb
    exact (e (ha.trans hb.symm)).elim
  · exact (h ⟨a,by rw [e]⟩).elim
  · rfl

theorem wbMoveRep {n : ℕ} (p q : PilePosition n)
    (hs : ∀ i, (p i).card = 2) (hm : pileMove n p q) :
    ∃ i j x y z w : Fin n, j.val = i.val + 1 ∧ x ≠ y ∧
      p i = {x,z} ∧ p j = {y,w} ∧ q i = {y,z} ∧ q j = {x,w} ∧
      (∀ k, k ≠ i → k ≠ j → q k = p k) := by
  obtain ⟨i,j,hij,x,hx,y,hy,hxy,rfl⟩ := hm
  have hne : i ≠ j := by intro h; subst j; omega
  have h₁ := Multiset.card_erase_of_mem hx
  have h₂ := Multiset.card_erase_of_mem hy
  rw [hs i] at h₁
  rw [hs j] at h₂
  have h₁' : (p i |>.erase x).card = 1 := h₁
  have h₂' : (p j |>.erase y).card = 1 := h₂
  obtain ⟨z,hz⟩ := Multiset.card_eq_one.mp h₁'
  obtain ⟨w,hw⟩ := Multiset.card_eq_one.mp h₂'
  refine ⟨i,j,x,y,z,w,hij,hxy,?_,?_,?_,?_,?_⟩
  · simpa [hz] using (Multiset.cons_erase hx).symm
  · simpa [hw] using (Multiset.cons_erase hy).symm
  · rw [Function.update_of_ne hne]
    simp [hz]
  · simp [hw]
  · intro k hki hkj
    rw [Function.update_of_ne hkj, Function.update_of_ne hki]

theorem wbMoveCard {n : ℕ} (p q : PilePosition n)
    (hs : ∀ i, (p i).card = 2) (hm : pileMove n p q) :
    ∀ i, (q i).card = 2 := by
  obtain ⟨a,b,x,y,z,w,hab,hxy,hpa,hpb,hqa,hqb,ho⟩ := wbMoveRep p q hs hm
  intro i
  by_cases hi : i=a
  · subst i; simp [hqa]
  by_cases hj : i=b
  · subst i; simp [hqb]
  rw [ho i hi hj,hs i]

theorem wbRunCard {n k : ℕ} (p : ℕ → PilePosition n) (hp : pileRun n k p) :
    ∀ t ≤ k, ∀ i, (p t i).card = 2 := by
  intro t
  induction t with
  | zero => intro _ i; rw [hp.1]; simp [pileStart]
  | succ t ih =>
    intro ht
    exact wbMoveCard (p t) (p (t+1)) (ih (by omega)) (hp.2.2 t (by omega))
