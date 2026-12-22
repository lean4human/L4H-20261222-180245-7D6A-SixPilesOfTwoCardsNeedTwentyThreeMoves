import Target
import LowerBound
import VectorReplay

theorem wbLocalEqual {n : ℕ} (x y z w : Fin n) (hxy : x ≠ y)
    (h : (wbSign x y - wbSign y x) + (wbSign z y - wbSign z x) +
          (wbSign x w - wbSign y w) +
          |wbHom ({y,z} : Multiset (Fin n)) - wbHom {x,z}| +
          |wbHom ({x,w} : Multiset (Fin n)) - wbHom {y,w}| = 6) :
    x < y ∧ x ≤ z ∧ z ≤ y ∧ x ≤ w ∧ w ≤ y := by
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
    split_ifs <;> norm_num; try omega
  have e₀ : wbSign x y - wbSign y x = 2 := by omega
  have e₁ : wbSign z y - wbSign z x +
      |wbHom ({y,z} : Multiset (Fin n)) - wbHom {x,z}| = 2 := by omega
  have e₂ : wbSign x w - wbSign y w +
      |wbHom ({x,w} : Multiset (Fin n)) - wbHom {y,w}| = 2 := by omega
  have hlt : x < y := by
    unfold wbSign at e₀
    split_ifs at e₀ <;> omega
  have hz' : x ≤ z ∧ z ≤ y := by
    rw [wbHom_two,wbHom_two] at e₁
    unfold wbSign at e₁
    split_ifs at e₁ <;> norm_num at e₁ <;> omega
  have hw' : x ≤ w ∧ w ≤ y := by
    rw [wbHom_two,wbHom_two] at e₂
    unfold wbSign at e₂
    split_ifs at e₂ <;> norm_num at e₂ <;> omega
  exact ⟨hlt,hz'.1,hz'.2,hw'.1,hw'.2⟩

theorem wbTightSpec {n : ℕ} (p q : PilePosition n)
    (hs : ∀ i, (p i).card = 2) (hm : pileMove n p q)
    (ht : wbPot p - wbPot q + ∑ i, wbEvent p q i = 6) :
    ∃ i j x y z w : Fin n, j.val = i.val + 1 ∧
      x < y ∧ x ≤ z ∧ z ≤ y ∧ x ≤ w ∧ w ≤ y ∧
      p i = {x,z} ∧ p j = {w,y} ∧ q i = {z,y} ∧ q j = {x,w} ∧
      (∀ k, k ≠ i → k ≠ j → q k = p k) := by
  obtain ⟨i,j,x,y,z,w,hij,hxy,hpa,hpb,hqa,hqb,ho⟩ := wbMoveRep p q hs hm
  have hne : i ≠ j := by intro e; subst j; omega
  have he : (∑ a ∈ wbOutside i j, wbEvent p q a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    obtain ⟨ha₁,ha₂⟩ := wbOutside_ne ha
    simp [wbEvent, ho a ha₁ ha₂]
  have hd := wbDelta p q i j x y z w hij hpa hpb hqa hqb ho
  rw [wbSplit i j hne,he,zero_add] at ht
  simp only [wbEvent,hpa,hpb,hqa,hqb] at ht
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := wbLocalEqual x y z w hxy (by linarith)
  refine ⟨i,j,x,y,z,w,hij,h₁,h₂,h₃,h₄,h₅,hpa,?_,?_,hqb,ho⟩
  · exact hpb.trans (Multiset.pair_comm _ _)
  · exact hqa.trans (Multiset.pair_comm _ _)

theorem wbRun22Tight (p : ℕ → PilePosition 6) (hp : pileRun 6 22 p) :
    ∀ t < 22, wbPot (p t) - wbPot (p (t+1)) + ∑ i, wbEvent (p t) (p (t+1)) i = 6 := by
  have he : ∀ i, 2 ≤ ∑ t ∈ Finset.range 22, wbEvent (p t) (p (t+1)) i := by
    intro i
    obtain ⟨t,ht,hh⟩ := wbEveryPile (by omega) p hp i
    exact wbEventTwice p hp i t ht hh
  have htotal : (12 : ℤ) ≤ ∑ t ∈ Finset.range 22, ∑ i, wbEvent (p t) (p (t+1)) i := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ : Fin 6, (2 : ℤ) := by decide
      _ ≤ _ := Finset.sum_le_sum (fun i _ => he i)
  let f := fun t : ℕ => wbPot (p t) - wbPot (p (t+1)) + ∑ i, wbEvent (p t) (p (t+1)) i
  have hs (t : ℕ) : (∑ s ∈ Finset.range t, f s) =
      wbPot (p 0) - wbPot (p t) + ∑ s ∈ Finset.range t, ∑ i, wbEvent (p s) (p (s+1)) i := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      dsimp only [f]
      ring
  have hbig : (132 : ℤ) ≤ ∑ s ∈ Finset.range 22, f s := by
    rw [hs, hp.1,hp.2.1,wbEndpointPot]
    norm_num
    linarith
  have hle (s : ℕ) (ht : s < 22) : f s ≤ 6 :=
    wbStep (p s) (p (s+1)) (wbRunCard p hp s (by omega)) (hp.2.2 s ht)
  intro t ht
  change f t = 6
  have hconst : (∑ _ ∈ (Finset.range 22).erase t, (6 : ℤ)) = 126 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr ht), Finset.card_range]
    norm_num
  have hrest : (∑ s ∈ (Finset.range 22).erase t, f s) ≤ 126 := by
    rw [← hconst]
    apply Finset.sum_le_sum
    intro s hs
    exact hle s (Finset.mem_range.mp (Finset.mem_of_mem_erase hs))
  have hsplit := Finset.sum_erase_add (Finset.range 22) f (Finset.mem_range.mpr ht)
  have hlast := hle t ht
  linarith
