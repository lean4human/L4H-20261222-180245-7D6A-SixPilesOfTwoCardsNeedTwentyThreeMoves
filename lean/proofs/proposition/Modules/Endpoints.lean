import Target
import Core

theorem wbEndpointPot {n : ℕ} :
    wbPot (pileStart n) - wbPot (pileGoal n) = 4 * (n : ℤ) * ((n : ℤ)-1) := by
  have hstart : wbPot (pileStart n) = ∑ a : Fin n, ∑ b : Fin n, if a < b then (4 : ℤ) else 0 := by
    unfold wbPot
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : a < b
    · rw [wbTerm,ite_eq_left h,ite_eq_left h]
      change wbPair {a,a} {b,b} = 4
      rw [wbPair_two]
      norm_num [wbSign,h]
    · simp [wbTerm,h]
  have hgoal : wbPot (pileGoal n) = ∑ a : Fin n, ∑ b : Fin n, if a < b then (-4 : ℤ) else 0 := by
    unfold wbPot
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : a < b
    · have hr : b.rev < a.rev := Fin.rev_lt_rev.mpr h
      rw [wbTerm,ite_eq_left h,ite_eq_left h]
      change wbPair {a.rev,a.rev} {b.rev,b.rev} = -4
      rw [wbPair_two]
      norm_num [wbSign,not_lt_of_ge hr.le,hr.ne.symm]
    · simp [wbTerm,h]
  have hcount (c : ℤ) :
      (∑ a : Fin n, ∑ b : Fin n, if a < b then c else 0) =
      (∑ b : Fin n, (b.val : ℤ)) * c := by
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_filter, Finset.sum_const]
    have hfilter : Finset.univ.filter (fun a : Fin n => a < b) = Finset.Iio b := by ext a; simp
    rw [hfilter,Fin.card_Iio]
    simp
  rw [hstart,hgoal,hcount,hcount]
  have hnat := Finset.sum_range_id_mul_two n
  have hcast : (∑ a ∈ Finset.range n, (a : ℤ)) * 2 = (n : ℤ) * ((n : ℤ)-1) := by
    cases n with
    | zero => simp
    | succ n =>
      have hs : (∑ a ∈ Finset.range (n+1), (a : ℤ)) * 2 = ((n : ℤ) + 1) * (n : ℤ) := by
        have h := congrArg (fun m : ℕ => (m : ℤ)) hnat
        push_cast at h
        simpa using h
      push_cast
      linarith only [hs]
  rw [Fin.sum_univ_eq_sum_range (fun a => (a : ℤ))]
  linarith

theorem wbEventTriangle {n : ℕ} (p : ℕ → PilePosition n) (i : Fin n) (s t : ℕ) :
    |wbHom (p (s+t) i) - wbHom (p s i)| ≤
      ∑ j ∈ Finset.range t, wbEvent (p (s+j)) (p (s+j+1)) i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := abs_sub_le (wbHom (p (s+t+1) i)) (wbHom (p (s+t) i)) (wbHom (p s i))
    rw [← Nat.add_assoc]
    calc
      |wbHom (p (s + t + 1) i) - wbHom (p s i)| ≤
          |wbHom (p (s+t+1) i) - wbHom (p (s+t) i)| +
            |wbHom (p (s+t) i) - wbHom (p s i)| := hstep
      _ ≤ |wbHom (p (s+t+1) i) - wbHom (p (s+t) i)| +
          ∑ j ∈ Finset.range t, wbEvent (p (s+j)) (p (s+j+1)) i :=
        add_le_add_right ih (|wbHom (p (s+t+1) i) - wbHom (p (s+t) i)|)
      _ = ∑ j ∈ Finset.range (t+1), wbEvent (p (s+j)) (p (s+j+1)) i := by
        rw [Finset.sum_range_succ]
        simp only [wbEvent, Nat.add_assoc]
        ring

theorem wbEventTwice {n k : ℕ} (p : ℕ → PilePosition n) (hp : pileRun n k p)
    (i : Fin n) (t : ℕ) (ht : t ≤ k) (hh : wbHom (p t i) = 0) :
    2 ≤ ∑ j ∈ Finset.range k, wbEvent (p j) (p (j+1)) i := by
  have hs : wbHom (p 0 i) = 1 := by
    rw [hp.1]
    change wbHom {i,i} = 1
    rw [wbHom_two,ite_eq_left rfl]
  have hg : wbHom (p k i) = 1 := by
    rw [hp.2.1]
    change wbHom {i.rev,i.rev} = 1
    rw [wbHom_two,ite_eq_left rfl]
  have h₁ := wbEventTriangle p i 0 t
  have h₂ := wbEventTriangle p i t (k-t)
  rw [Nat.add_sub_of_le ht,hg,hh] at h₂
  simp [hs,hh] at h₁
  norm_num at h₂
  rw [← Nat.add_sub_of_le ht, Finset.sum_range_add]
  omega

theorem wbFixed {n k : ℕ} (p : ℕ → PilePosition n) (hp : pileRun n k p) (i : Fin n)
    (hh : ∀ t ≤ k, wbHom (p t i) ≠ 0) :
    ∀ t ≤ k, p t i = {i,i} := by
  intro t
  induction t with
  | zero => intro _; rw [hp.1]; rfl
  | succ t ih =>
    intro ht
    obtain ⟨a,b,x,y,z,w,hab,hxy,hpa,hpb,hqa,hqb,ho⟩ :=
      wbMoveRep _ _ (wbRunCard p hp t (by omega)) (hp.2.2 t (by omega))
    by_cases ha : i = a
    · subst i
      have hx := hh t (by omega)
      have hy := hh (t+1) ht
      rw [hpa,wbHom_two] at hx
      rw [hqa,wbHom_two] at hy
      by_cases he : x = z
      · have he' : y ≠ z := fun h => hxy (he.trans h.symm)
        simp [he'] at hy
      · simp [he] at hx
    by_cases hb : i = b
    · subst i
      have hx := hh t (by omega)
      have hy := hh (t+1) ht
      rw [hpb,wbHom_two] at hx
      rw [hqb,wbHom_two] at hy
      by_cases he : y = w
      · have he' : x ≠ w := fun h => hxy (h.trans he.symm)
        simp [he'] at hy
      · simp [he] at hx
    rw [ho i ha hb, ih (by omega)]

theorem wbTrace {n : ℕ} (p q : PilePosition n) (hcard : ∀ a, (p a).card = 2)
    (hm : pileMove n p q) (j c : Fin n) (hc : c ∈ q j) :
    ∃ j' : Fin n, j.val ≤ j'.val + 1 ∧ c ∈ p j' := by
  obtain ⟨a,b,x,y,z,w,hab,hxy,hpa,hpb,hqa,hqb,ho⟩ := wbMoveRep p q hcard hm
  by_cases ha : j = a
  · subst j
    rw [hqa] at hc
    change c ∈ y ::ₘ {z} at hc
    simp only [Multiset.mem_cons,Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨b, by omega, by simp [hpb]⟩
    · exact ⟨a, by omega, by simp [hpa]⟩
  by_cases hb : j = b
  · subst j
    rw [hqb] at hc
    change c ∈ x ::ₘ {w} at hc
    simp only [Multiset.mem_cons,Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨a, by omega, by simp [hpa]⟩
    · exact ⟨b, by omega, by simp [hpb]⟩
  exact ⟨j, by omega, ho j ha hb ▸ hc⟩

theorem wbEveryPile {n k : ℕ} (hn : 2 ≤ n) (p : ℕ → PilePosition n) (hp : pileRun n k p)
    (i : Fin n) : ∃ t ≤ k, wbHom (p t i) = 0 := by
  by_contra! h
  have hfixed := wbFixed p hp i h
  let zero : Fin n := ⟨0, by omega⟩
  let last : Fin n := zero.rev
  have hlast : last.val = n - 1 := by simp [last, zero, Fin.rev]
  have hzero : last ≠ zero := by
    intro e
    have e' := congrArg Fin.val e
    change last.val = 0 at e'
    omega
  by_cases hi : i = zero
  · subst i
    have hlastmem : last ∈ p k zero := by rw [hp.2.1]; simp [pileGoal,last]
    rw [hfixed k le_rfl] at hlastmem
    simp [hzero] at hlastmem
  have hz (t : ℕ) (ht : t ≤ k) (j : Fin n) (hij : i.val ≤ j.val) : zero ∉ p t j := by
    induction t generalizing j with
    | zero =>
      rw [hp.1]
      have hne : zero ≠ j := by
        intro e
        subst j
        exact hi (Fin.ext (by change i.val ≤ 0 at hij; change i.val = 0; omega))
      simp [pileStart,hne]
    | succ t ih =>
      intro hmem
      by_cases he : j = i
      · subst j; simp [hfixed (t+1) ht, Ne.symm hi] at hmem
      obtain ⟨j',hj',hm⟩ := wbTrace _ _ (wbRunCard p hp t (by omega))
        (hp.2.2 t (by omega)) j zero hmem
      have hne : j.val ≠ i.val := fun e => he (Fin.ext e)
      exact ih (by omega) j' (by omega) hm
  have hlastmem : zero ∈ p k last := by
    rw [hp.2.1]
    simp [pileGoal,last]
  exact hz k le_rfl last (by have := i.isLt; omega) hlastmem
