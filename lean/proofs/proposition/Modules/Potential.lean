import Target
import Core

def wbOutside {n : ℕ} (i j : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase i).erase j

theorem wbSplit {n : ℕ} (i j : Fin n) (hne : i ≠ j) (f : Fin n → ℤ) :
    (∑ k, f k) = (∑ k ∈ wbOutside i j, f k) + f i + f j := by
  have h₁ := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have hj : j ∈ Finset.univ.erase i := by simp [hne.symm]
  have h₂ := Finset.sum_erase_add (Finset.univ.erase i) f hj
  unfold wbOutside
  linarith

theorem wbOutside_ne {n : ℕ} {i j k : Fin n} (h : k ∈ wbOutside i j) :
    k ≠ i ∧ k ≠ j := by
  simpa [wbOutside, and_comm] using h

theorem wbDecompose {n : ℕ} (p : PilePosition n) (i j : Fin n) (hij : i < j) :
    wbPot p =
      (∑ a ∈ wbOutside i j, ∑ b ∈ wbOutside i j, wbTerm p a b) +
      (∑ a ∈ wbOutside i j, (wbTerm p a i + wbTerm p a j +
                                    wbTerm p i a + wbTerm p j a)) +
      wbPair (p i) (p j) := by
  unfold wbPot
  rw [wbSplit i j hij.ne]
  have hrow (a : Fin n) :
      (∑ b, wbTerm p a b) =
        (∑ b ∈ wbOutside i j, wbTerm p a b) + wbTerm p a i + wbTerm p a j :=
    wbSplit i j hij.ne _
  simp_rw [hrow]
  simp only [Finset.sum_add_distrib]
  simp [wbTerm, hij, not_lt_of_ge hij.le]
  ring

theorem wbMixed {n : ℕ} (p q : PilePosition n) (i j k : Fin n)
    (hij : j.val = i.val + 1) (hki : k ≠ i) (hkj : k ≠ j) (hk : q k = p k)
    (hadd : p i + p j = q i + q j) :
    wbTerm p k i + wbTerm p k j + wbTerm p i k + wbTerm p j k =
    wbTerm q k i + wbTerm q k j + wbTerm q i k + wbTerm q j k := by
  have hlt : k < i ∨ j < k := by
    have hi : k.val ≠ i.val := by exact fun h => hki (Fin.ext h)
    have hj : k.val ≠ j.val := by exact fun h => hkj (Fin.ext h)
    change k.val < i.val ∨ j.val < k.val
    omega
  have hij' : i < j := by change i.val < j.val; omega
  rcases hlt with h | h
  · simp [wbTerm, h, h.trans hij', not_lt_of_ge h.le,
      not_lt_of_ge (h.trans hij').le, hk]
    simpa only [wbPair_add_right] using congrArg (wbPair (p k)) hadd
  · simp [wbTerm, h, hij'.trans h, not_lt_of_ge h.le,
      not_lt_of_ge (hij'.trans h).le, hk]
    simpa only [wbPair_add_left] using congrArg (fun s => wbPair s (p k)) hadd

theorem wbDelta {n : ℕ} (p q : PilePosition n) (i j x y z w : Fin n)
    (hij : j.val = i.val + 1) (hpa : p i = {x,z}) (hpb : p j = {y,w})
    (hqa : q i = {y,z}) (hqb : q j = {x,w})
    (ho : ∀ k, k ≠ i → k ≠ j → q k = p k) :
    wbPot q - wbPot p =
      (wbSign y x - wbSign x y) + (wbSign z x - wbSign z y) +
      (wbSign y w - wbSign x w) := by
  have hl : i < j := by change i.val < j.val; omega
  have hadd : p i + p j = q i + q j := by
    rw [hpa,hpb,hqa,hqb]
    change ({x} : Multiset (Fin n)) + {z} + ({y} + {w}) = {y} + {z} + ({x} + {w})
    ac_rfl
  have hout :
      (∑ a ∈ wbOutside i j, ∑ b ∈ wbOutside i j, wbTerm p a b) =
      (∑ a ∈ wbOutside i j, ∑ b ∈ wbOutside i j, wbTerm q a b) := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    obtain ⟨ha₁,ha₂⟩ := wbOutside_ne ha
    obtain ⟨hb₁,hb₂⟩ := wbOutside_ne hb
    simp [wbTerm,ho a ha₁ ha₂,ho b hb₁ hb₂]
  have hmix :
      (∑ a ∈ wbOutside i j, (wbTerm p a i + wbTerm p a j +
                                wbTerm p i a + wbTerm p j a)) =
      (∑ a ∈ wbOutside i j, (wbTerm q a i + wbTerm q a j +
                                wbTerm q i a + wbTerm q j a)) := by
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨ha₁,ha₂⟩ := wbOutside_ne ha
    exact wbMixed p q i j a hij ha₁ ha₂ (ho a ha₁ ha₂) hadd
  rw [wbDecompose p i j hl, wbDecompose q i j hl, ← hout, ← hmix,
      hpa,hpb,hqa,hqb,wbPair_two,wbPair_two]
  ring

theorem wbLocal {n : ℕ} (x y z w : Fin n) (hxy : x ≠ y) :
    (wbSign x y - wbSign y x) + (wbSign z y - wbSign z x) +
      (wbSign x w - wbSign y w) +
      |wbHom ({y,z} : Multiset (Fin n)) - wbHom {x,z}| +
      |wbHom ({x,w} : Multiset (Fin n)) - wbHom {y,w}| ≤ 6 := by
  have hpair : wbSign x y - wbSign y x ≤ 2 := by
    unfold wbSign
    split_ifs <;> norm_num
  have hz : wbSign z y - wbSign z x +
      |wbHom ({y,z} : Multiset (Fin n)) - wbHom {x,z}| ≤ 2 := by
    rw [wbHom_two,wbHom_two]
    unfold wbSign
    split_ifs <;> norm_num <;> try omega
  have hw : wbSign x w - wbSign y w +
      |wbHom ({x,w} : Multiset (Fin n)) - wbHom {y,w}| ≤ 2 := by
    rw [wbHom_two,wbHom_two]
    unfold wbSign
    split_ifs <;> norm_num ; try omega
  omega

theorem wbStep {n : ℕ} (p q : PilePosition n)
    (hs : ∀ i, (p i).card = 2) (hm : pileMove n p q) :
    wbPot p - wbPot q + ∑ i, wbEvent p q i ≤ 6 := by
  obtain ⟨i,j,x,y,z,w,hij,hxy,hpa,hpb,hqa,hqb,ho⟩ := wbMoveRep p q hs hm
  have hne : i ≠ j := by intro e; subst j; omega
  have he :
      (∑ a ∈ wbOutside i j, wbEvent p q a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    obtain ⟨ha₁,ha₂⟩ := wbOutside_ne ha
    simp [wbEvent, ho a ha₁ ha₂]
  have hd := wbDelta p q i j x y z w hij hpa hpb hqa hqb ho
  rw [wbSplit i j hne,he,zero_add]
  have hh := wbLocal x y z w hxy
  simp only [wbEvent,hpa,hpb,hqa,hqb]
  linarith
