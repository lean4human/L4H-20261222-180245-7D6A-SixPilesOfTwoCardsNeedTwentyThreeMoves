import Target
import Search

def sixEncode (p : wpVector 6) : ℕ :=
  (p[0]).1.val * 362797056 + (p[0]).2.val * 60466176 +
  (p[1]).1.val * 10077696 + (p[1]).2.val * 1679616 +
  (p[2]).1.val * 279936 + (p[2]).2.val * 46656 +
  (p[3]).1.val * 7776 + (p[3]).2.val * 1296 +
  (p[4]).1.val * 216 + (p[4]).2.val * 36 +
  (p[5]).1.val * 6 + (p[5]).2.val

def sixDecode (m : ℕ) : wpVector 6 :=
  Vector.ofFn fun i => (⟨(m / (36^(5-i.val)) / 6) % 6, by omega⟩,
                        ⟨(m / (36^(5-i.val))) % 6, by omega⟩)

theorem sixDecodeEncode (p : wpVector 6) : sixDecode (sixEncode p) = p := by
  apply Vector.ext
  intro i hi
  have h0 := And.intro (p[0].1.isLt) (p[0].2.isLt)
  have h1 := And.intro (p[1].1.isLt) (p[1].2.isLt)
  have h2 := And.intro (p[2].1.isLt) (p[2].2.isLt)
  have h3 := And.intro (p[3].1.isLt) (p[3].2.isLt)
  have h4 := And.intro (p[4].1.isLt) (p[4].2.isLt)
  have h5 := And.intro (p[5].1.isLt) (p[5].2.isLt)
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rw [sixDecode,Vector.getElem_ofFn] <;>
    apply Prod.ext <;> apply Fin.ext <;>
    norm_num [sixEncode] <;> omega

def sixBinMem (a : Array Nat) (x : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      if h : mid < a.size then
        if a[mid] = x then true
        else if a[mid] < x then sixBinMem a x fuel (mid+1) hi
        else sixBinMem a x fuel lo mid
      else false
    else false

theorem sixBinSound (a : Array Nat) (x : Nat) (f lo hi : Nat)
    (h : sixBinMem a x f lo hi = true) : x ∈ a.toList := by
  induction f generalizing lo hi with
  | zero => simp [sixBinMem] at h
  | succ f ih =>
    simp only [sixBinMem] at h
    split at h
    next hlt =>
      split at h
      next hidx =>
        split at h
        next e =>
          rw [← e]
          exact List.getElem_mem (l := a.toList) (n := (lo+hi)/2) (by simpa using hidx)
        next _ =>
          split at h
          · exact ih _ _ h
          · exact ih _ _ h
      next => contradiction
    next => contradiction

def sixVerified (depth : ℕ) (src : List Nat) (dst : Array Nat) : Bool :=
  src.all fun x =>
    (sixNext (sixDecode x) (22-(depth+1))).all fun p =>
      sixBinMem dst (sixEncode p) 12 0 dst.size

theorem sixVerifiedSound (depth : ℕ) (src : List Nat) (dst : Array Nat)
    (h : sixVerified depth src dst = true) (s : wpVector 6)
    (hs : sixEncode s ∈ src) (q : wpVector 6) (hq : q ∈ sixNext s (22-(depth+1))) :
    sixEncode q ∈ dst.toList := by
  unfold sixVerified at h
  have h1 := List.all_eq_true.mp h (sixEncode s) hs
  rw [sixDecodeEncode] at h1
  have h2 := List.all_eq_true.mp h1 q hq
  exact sixBinSound _ _ _ _ _ h2

theorem sixVerified_append (depth : ℕ) (a b : List Nat) (dst : Array Nat) :
    sixVerified depth (a ++ b) dst = (sixVerified depth a dst && sixVerified depth b dst) := by
  simp [sixVerified, List.all_append]
