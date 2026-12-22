import Target
import Core
import Potential
import Endpoints

def winklerBound (n : ℕ) : ℕ := (n * (2 * n - 1) + 2) / 3

theorem wbSumSteps {n k : ℕ} (p : ℕ → PilePosition n) (hp : pileRun n k p) :
    ∀ t ≤ k, wbPot (p 0) - wbPot (p t) +
      (∑ s ∈ Finset.range t, ∑ i, wbEvent (p s) (p (s+1)) i) ≤ 6 * (t : ℤ) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro ht
    have h₁ := ih (by omega)
    have h₂ := wbStep (p t) (p (t+1)) (wbRunCard p hp t (by omega)) (hp.2.2 t (by omega))
    rw [Finset.sum_range_succ]
    push_cast
    linarith only [h₁,h₂]

theorem wbLowerBound : ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, pileSolvable n k → winklerBound n ≤ k := by
  intro n hn k hk
  obtain ⟨p,hp⟩ := hk
  have he : ∀ i, 2 ≤ ∑ t ∈ Finset.range k, wbEvent (p t) (p (t+1)) i := by
    intro i
    obtain ⟨t,ht,hh⟩ := wbEveryPile hn p hp i
    exact wbEventTwice p hp i t ht hh
  have htotal : (2 : ℤ) * n ≤ ∑ t ∈ Finset.range k, ∑ i, wbEvent (p t) (p (t+1)) i := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ : Fin n, (2 : ℤ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun i _ => he i)
  have hsteps := wbSumSteps p hp k le_rfl
  rw [hp.1,hp.2.1,wbEndpointPot] at hsteps
  have hbound : (n : ℤ) * (2 * (n : ℤ) - 1) ≤ 3 * (k : ℤ) := by
    linarith only [hsteps,htotal]
  have hcast : ((n * (2*n-1) : ℕ) : ℤ) ≤ ((3*k : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (show 1 ≤ 2*n by omega)]
    exact hbound
  have hnat : n * (2*n-1) ≤ 3*k := by exact_mod_cast hcast
  unfold winklerBound
  omega
