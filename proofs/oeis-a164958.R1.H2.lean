import OMAReductions.R_oeis_a164958_R1

open OMA.S_oeis_a164958

private theorem lowerMono (k : ℝ) (hk : 0 < k) {u v : ℕ} (h : u ≤ v) :
    Nat.primeCounting ⌊(u:ℝ)/k⌋₊ ≤ Nat.primeCounting ⌊(v:ℝ)/k⌋₊ :=
  Nat.monotone_primeCounting (Nat.floor_mono
    (div_le_div_of_nonneg_right (by exact_mod_cast h) hk.le))

private theorem firstHit (k : ℝ) (hk : 0 < k) (s t d : ℕ)
    (hs : labosCount k s < d) (ht : d ≤ labosCount k t) (hst : s ≤ t) :
    ∃ p : ℕ, s < p ∧ p ≤ t ∧ p.Prime ∧ labosCount k p = d ∧
      ∀ a : ℕ, s ≤ a → a < p → labosCount k a < d := by
  classical
  have ex : ∃ n : ℕ, s ≤ n ∧ d ≤ labosCount k n := ⟨t,hst,ht⟩
  let p := Nat.find ex
  obtain ⟨sp,dp⟩ := Nat.find_spec ex
  change s ≤ p at sp
  change d ≤ labosCount k p at dp
  have lt : s < p := by
    exact lt_of_le_of_ne sp (by intro h;rw [h] at hs;omega)
  have prev (a : ℕ) (sa : s ≤ a) (ap : a < p) : labosCount k a < d :=
    lt_of_not_ge (fun h => Nat.find_min ex ap ⟨sa,h⟩)
  have small := prev (p-1) (by omega) (by omega)
  have ec : Nat.primeCounting p = Nat.primeCounting (p-1) +
      (if p.Prime then 1 else 0) := by
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p),Nat.count_succ]
  have low := lowerMono k hk (show p-1 ≤ p by omega)
  refine ⟨p,lt,Nat.find_min' ex ⟨hst,ht⟩,?_,?_,prev⟩
  · by_contra hn
    rw [if_neg hn] at ec
    unfold labosCount at small dp
    omega
  · unfold labosCount at small dp ⊢
    split at ec <;> omega

private theorem gain (q i j : ℕ) (hp : q.Prime) (hi : i < q) (hj : q ≤ j) :
    i.primeCounting < j.primeCounting :=
  lt_of_le_of_lt (Nat.count_monotone Nat.Prime (show i+1 ≤ q from hi))
    (Nat.count_strict_mono hp (show q < j+1 by omega))

private theorem atMostOne (p t : ℕ) (_tp : t < p) (h : ∀ q : ℕ, q.Prime → t < q → ¬ q < p) :
    p.primeCounting ≤ t.primeCounting + 1 := by
  have sub : p.primesLE ⊆ insert p t.primesLE := by
    intro q hq
    obtain ⟨qp,pr⟩ := Nat.mem_primesLE.mp hq
    by_cases qt : q ≤ t
    · exact Finset.mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨qt,pr⟩)
    · have eq := le_antisymm qp (le_of_not_gt (h q pr (by omega)))
      exact Finset.mem_insert.mpr (.inl eq)
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting]
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_oeis_a164958_R1.H2 := by
  intro k hk y z w hyz hzw h3 sep fall rise
  have hk0 : 0 < k := by linarith
  obtain ⟨p,zp,_,pr,ep,prev⟩ := firstHit k hk0 z w (labosCount k z+2)
    (by omega) rise hzw.le
  refine ⟨p,zp,pr,?_,?_⟩
  · have zero : labosCount k 0 = 0 := by simp [labosCount]
    obtain ⟨a,_,ay,_,ea,_⟩ := firstHit k hk0 0 y _ (by rw [zero];omega) fall (by omega)
    rintro ⟨n,_,e,h⟩
    exact h a (by omega) (by omega)
  · let U := ⌊(p:ℝ)/k⌋₊
    let V := ⌊(z:ℝ)/k⌋₊
    have vu : V ≤ U := Nat.floor_mono (div_le_div_of_nonneg_right
      (by exact_mod_cast zp.le : (z:ℝ) ≤ p) hk0.le)
    have hu : 3 ≤ U := h3.trans vu
    let r := Nat.findGreatest Nat.Prime U
    have hr : r.Prime := Nat.findGreatest_spec hu (by decide : Nat.Prime 3)
    have r3 : 3 ≤ r := Nat.le_findGreatest hu (by decide : Nat.Prime 3)
    have ru : r ≤ U := Nat.findGreatest_le _
    let m := Nat.count Nat.Prime r
    have nth : Nat.nth Nat.Prime m = r := Nat.nth_count hr
    have next : U < Nat.nth Nat.Prime (m+1) := by
      have inf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
      have rn := Nat.nth_strictMono inf (show m < m+1 by omega)
      rw [nth] at rn
      exact lt_of_not_ge (fun le => Nat.findGreatest_is_greatest rn le (Nat.prime_nth_prime _))
    have krp : k*r ≤ (p:ℝ) := by
      rw [mul_comm]
      exact (le_div_iff₀ hk0).mp ((Nat.le_floor_iff (by positivity)).mp ru)
    have rp : k*r < (p:ℝ) := by
      by_cases vr : V ≤ r
      · exact lt_of_le_of_ne krp (sep r p vr hr pr)
      · have L : (r:ℝ) ≤ (z:ℝ)/k :=
          (Nat.le_floor_iff (by positivity)).mp (le_of_not_ge vr)
        rw [mul_comm]
        exact ((le_div_iff₀ hk0).mp L).trans_lt (by exact_mod_cast zp)
    refine ⟨m,?_⟩
    rw [nth]
    refine ⟨r3,(lt_div_iff₀ hk0).mpr (by rwa [mul_comm]),
      (Nat.floor_lt (by positivity)).mp next,?_⟩
    by_contra hnone
    have no : ∀ q : ℕ, q.Prime → k*r < (q:ℝ) → ¬ q < p :=
      fun q hq h1 h2 => hnone ⟨q,hq,h1,h2⟩
    by_cases rz : k*r ≤ (z:ℝ)
    · have ub := atMostOne p z zp (fun q hq zq => no q hq
        (rz.trans_lt (by exact_mod_cast zq)))
      have low := lowerMono k hk0 zp.le
      unfold labosCount at ep
      omega
    · let t := ⌈k*(r:ℝ)⌉₊ - 1
      have zc : z < ⌈k*(r:ℝ)⌉₊ := Nat.lt_ceil.mpr (lt_of_not_ge rz)
      have cp : ⌈k*(r:ℝ)⌉₊ ≤ p := Nat.ceil_le.mpr rp.le
      have zt : z ≤ t := by unfold t;omega
      have tp : t < p := by unfold t;omega
      have tr : (t:ℝ) < k*r := Nat.lt_ceil.mp (by unfold t;omega)
      have ub := atMostOne p t tp (fun q hq tq => no q hq (by
        have le : ⌈k*(r:ℝ)⌉₊ ≤ q := by unfold t at tq;omega
        have ne := sep r q (by
          by_contra! hr'
          have l : (r:ℝ) ≤ (z:ℝ)/k := (Nat.le_floor_iff (by positivity)).mp hr'.le
          exact rz (by rw [mul_comm];exact (le_div_iff₀ hk0).mp l)) hr hq
        exact lt_of_le_of_ne (Nat.ceil_le.mp le) ne))
      have tl : ⌊(t:ℝ)/k⌋₊ < r := (Nat.floor_lt (by positivity)).mpr
        ((div_lt_iff₀ hk0).mpr (by rwa [mul_comm]))
      have bl := gain _ _ _ hr tl ru
      have sm := prev t zt tp
      change Nat.primeCounting ⌊(t:ℝ)/k⌋₊ < Nat.primeCounting ⌊(p:ℝ)/k⌋₊ at bl
      unfold labosCount at ep sm
      omega
