import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R2_H3_R1

/-!
# At most 32 million repeated odd primes when 223 has a non-simple supplier

For @perturbedmuffin's PR #105776 we use that the prime contributing 223
has exponent divisible by 111. It consumes the unique factor 223. Among
the six prescribed odd primes only 19 and 31 can divide p+1 for a simple
prime p outside those six.

If the cardinality reaches 32 million, admissibility gives a reciprocal sum
at most 6/10^11. Each repeated prime exceeds 16 billion, so the witness
dividing 2^m + 1 and divisibility by 16 force m ≥ 48. We apply @adammcarter's
path bound recursively, using a smooth tail bound as in @zerofear3k's
note #349581.

After each prefix, a/b is the fraction still missing from the target 2.
The remaining primes satisfy p+1 > b/a. A terminal and all the primes on
its path can account for at most 2/(p+1) in the complement of the inverse
product. We enumerate possible terminal successors up to 30*b/a, multiply
by the least remaining prime's abundance factor, and repeat. Beyond this
threshold we pay once per available prefix prime, plus a dyadic tail and
the uniform smooth bound. All costs are rounded upwards at scale 10^18.
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace LargeRepeat

private def R : ℕ := 16000000000
private def M : ℕ := 10^18
private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

-- Products of trial divisors. We discard only when a gcd is a proper factor.
private def screen (m p : ℕ) : Bool :=
  let d := Nat.gcd p m
  d == 1 || d == p

private def keep (p : ℕ) : Bool :=
  screen 3618269760797874245268218475336558958169739607165321949764739618460404005892550300568247184485191503 p &&
  screen 1565165 p && screen 9621822067 p && screen 35396034660456525001 p &&
  screen 3528781431107 p && screen 6619703 p

private def seeds (u : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | h :: t =>
    let l := seeds u t
    l ++ (l.filter (fun v => h*v ≤ u)).map (h * ·)

private def dyads (lo u : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n =>
    if u < n then [] else
    let l := dyads lo u k (2*n)
    if decide (lo < n) && keep (n-1) then n :: l else l

private def roots (lo u : ℕ) (H : List ℕ) :=
  (seeds u H).flatMap fun v => dyads lo u 67 (2*v)

private def cost (l : List ℕ) (x : ℕ) : ℕ :=
  ((l.filter (fun n => x ≤ n)).map fun n => 2*M/n+1).sum

private def tail (u : ℕ) (H : List ℕ) : ℕ := 300010001 + (2*H.length + 4)*M/u

private def nextH (H : List ℕ) (n : ℕ) : List ℕ := (n-1) :: H.filter (fun h => n % h != 0)

private def scan : ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k+1, H, lo, a, b =>
    let u := 30*b/a
    let l := roots (max lo (b/a)) u H
    let g := a*M/b
    let t := tail u H
    decide (0 < u ∧ u < R ∧ t < g) && l.all fun n =>
      decide (t + cost l n < g) || scan k (nextH H n) n (a*n-b) (b*(n-1))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem certificate :
    scan 15 [19,31] 152 275 131347 = true := by
  decide +kernel

private lemma screen_ok (m : ℕ) {p : ℕ} (hp : p.Prime) : screen m p = true := by
  simpa [screen] using hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p m)

private lemma seed_mem {u v : ℕ} {H : List ℕ}
    (good : ∀ h ∈ H, Nat.Prime h) (hv : v ≤ u)
    (dv : v ∣ H.prod) : v ∈ seeds u H := by
  induction H generalizing v with
  | nil => simpa [seeds] using dv
  | cons h t ih =>
    have ph := good h (by simp)
    have tg : ∀ q ∈ t, Nat.Prime q := fun q hq => good q (by simp [hq])
    have dv' : v ∣ h * t.prod := dv
    simp only [seeds,List.mem_append]
    by_cases d : h ∣ v
    · obtain ⟨w,rfl⟩ := d
      have hw : w ≤ u := le_trans (Nat.le_mul_of_pos_left w ph.pos) hv
      exact Or.inr (List.mem_map.mpr ⟨w,List.mem_filter.mpr
        ⟨ih tg hw (Nat.dvd_of_mul_dvd_mul_left ph.pos dv'),decide_eq_true hv⟩,rfl⟩)
    · exact Or.inl (ih tg hv ((ph.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left dv'))

private def Supported (S : Finset ℕ) (H : List ℕ) (n : ℕ) : Prop :=
  ∀ c : ℕ, c.Prime → c ∣ n → c = 2 ∨ c ∈ S ∨ (c ∈ H ∧ ¬c^2 ∣ n)

private lemma odd_part {u n : ℕ} {H : List ℕ} {S : Finset ℕ}
    (good : ∀ h ∈ H, Nat.Prime h) (hn : 0 < n) (even : 2 ∣ n)
    (supp : Supported S H n) (no : ∀ c ∈ S, ¬ c ∣ n) (le : n ≤ u) :
    ∃ v ∈ seeds u H, ∃ i : ℕ, n = 2^i * (2*v) := by
  obtain ⟨k,v,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have dv : v ∣ n := eq ▸ dvd_mul_left _ _
  have seed : v ∣ H.prod := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
    intro p i hp hi
    by_cases h0 : i = 0
    · simp [h0]
    have pi : p ∣ v := dvd_trans (dvd_pow_self p h0) hi
    rcases supp p hp (dvd_trans pi dv) with rfl | hs | ⟨mem,ns⟩
    · exact (odd.not_two_dvd_nat pi).elim
    · exact (no p hs (pi.trans dv)).elim
    · have small : i = 1 := by
        by_contra bad
        exact ns (dvd_trans (pow_dvd_pow p (by omega : 2 ≤ i)) (dvd_trans hi dv))
      rw [small,pow_one]
      exact List.dvd_prod mem
  refine ⟨v,seed_mem good (le_trans (Nat.le_of_dvd hn dv) le) seed,?_⟩
  cases k with
  | zero => simp only [pow_zero,one_mul] at eq; exact (odd.not_two_dvd_nat (eq ▸ even)).elim
  | succ i => exact ⟨i,by rw [eq,pow_succ,mul_assoc]⟩

private lemma dyad_mem {lo u n v i k : ℕ} (h : n = 2^i * v) (le : n ≤ u)
    (lt : lo < n) (pass : keep (n-1) = true) (fuel : i < k) : n ∈ dyads lo u k v := by
  induction k generalizing i v with
  | zero => omega
  | succ k ih =>
    have vu : v ≤ u := le_trans (Nat.le_mul_of_pos_left v (by positivity : 0 < 2^i)) (h ▸ le)
    rw [dyads,if_neg (not_lt.mpr vu)]
    cases i with
    | zero => simp only [pow_zero,one_mul] at h; subst v; simp [lt,pass]
    | succ j =>
      rw [pow_succ,mul_assoc] at h
      have mem := ih h (by omega)
      split <;> simp [mem]

private lemma root_mem {lo u p : ℕ} {H : List ℕ} {S : Finset ℕ}
    (large : ∀ z ∈ S, R ≤ z) (good : ∀ h ∈ H, Nat.Prime h)
    (hp : p.Prime) (even : 2 ∣ p+1)
    (supp : Supported S H (p+1)) (lt : lo < p+1) (le : p+1 ≤ u) (bound : u < R) :
    p+1 ∈ roots lo u H := by
  have hi := lt_of_le_of_lt le bound
  have no : ∀ z ∈ S, ¬z ∣ p+1 := fun z hz d =>
    (not_le_of_gt hi) ((large z hz).trans (Nat.le_of_dvd (by omega) d))
  obtain ⟨v,hv,i,e⟩ := odd_part good (by omega) even supp no le
  refine List.mem_flatMap.mpr ⟨v,hv,dyad_mem e le lt ?_ ?_⟩
  · rw [Nat.add_sub_cancel]
    simp only [keep,Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨screen_ok _ hp,screen_ok _ hp⟩,screen_ok _ hp⟩,screen_ok _ hp⟩,
      screen_ok _ hp⟩,screen_ok _ hp⟩
  · have h : 2^i ∣ p+1 := e ▸ dvd_mul_right _ _
    by_contra! bad
    exact (not_le_of_gt hi) ((by decide : R ≤ 2^67).trans
      ((Nat.pow_le_pow_right (by decide) bad).trans (Nat.le_of_dvd (by omega) h)))

private def W (n : ℕ) : ℚ := 2 / (n : ℚ)

private lemma cover {T : Finset ℕ} (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ n ∈ T, P n ∨ Q n) {a b : ℚ}
    (pa : ∀ X : Finset ℕ, X ⊆ T → (∀ n ∈ X, P n) → ∑ n ∈ X, W n ≤ a)
    (qb : ∀ X : Finset ℕ, X ⊆ T → (∀ n ∈ X, Q n) → ∑ n ∈ X, W n ≤ b) :
    ∑ n ∈ T, W n ≤ a+b := by
  rw [← sum_filter_add_sum_filter_not T P]
  exact add_le_add (pa _ (filter_subset _ _) fun _ hn => (mem_filter.mp hn).2)
    (qb _ (filter_subset _ _) fun n hn => (h n (mem_filter.mp hn).1).resolve_left (mem_filter.mp hn).2)

private lemma scaled {X : Finset ℕ} {d : ℕ} (hd : 0 < d) (dv : ∀ n ∈ X, d ∣ n)
    (h : ∑ n ∈ X.image (· / d), W n ≤ 5) : ∑ n ∈ X, W n ≤ 5 / (d : ℚ) := by
  have eq : ∀ n ∈ X, n/d*d = n := fun n hn => Nat.div_mul_cancel (dv n hn)
  refine le_trans (b := (∑ n ∈ X.image (· / d), W n) / (d : ℚ)) ?_
    (div_le_div_of_nonneg_right h (by positivity))
  rw [sum_image,Finset.sum_div]
  · refine le_of_eq (sum_congr rfl ?_)
    intro n hn
    rw [W,W,div_div,← Nat.cast_mul,eq n hn]
  · intro x hx y hy e
    exact (eq x hx).symm.trans ((congrArg (· * d) e).trans (eq y hy))

private lemma lower (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 + ∑ i ∈ s, (f i-1) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have f1 := hf a (mem_insert_self a s)
    have rest := fun i hi => hf i (mem_insert_of_mem hi)
    have f2 := Finset.one_le_prod rest
    rw [sum_insert ha,prod_insert ha]
    nlinarith [ih rest]

private def rho (z : ℕ) : ℚ := 1/(z:ℚ)
private lemma capSum (S : Finset ℕ) (ad : ∀ z ∈ S, S.card + 3 ≤ z)
    (cap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (k : ℕ) (hk : k ≤ S.card) : ((k:ℚ)+3) * (∑ z ∈ S, rho z) ≤ 4/2097 := by
  let f := fun z : ℕ => ((z:ℚ)+1)/(z-2-(S.card:ℚ))
  have term : ∀ z ∈ S, ((k:ℚ)+3)*rho z ≤ f z - 1 := by
    intro z hz
    have h1 : (S.card:ℚ)+3 ≤ z := by exact_mod_cast ad z hz
    have h2 : (k:ℚ) ≤ S.card := by exact_mod_cast hk
    have h3 : (0:ℚ) < z - 2 - S.card := by linarith
    have h4 : (0:ℚ) < z := by linarith
    unfold f rho
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h2 h4.le]
  have hi : ∀ z ∈ S, 1 ≤ f z := by
    intro z hz
    have h : 0 ≤ ((k:ℚ)+3)*rho z := by unfold rho;positivity
    linarith [term _ hz]
  rw [mul_sum]
  exact (sum_le_sum term).trans (by linarith [(lower S f hi).trans cap])

private lemma abundance {m K K' : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK : 0 < K)
    (eq : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have e := congrArg (fun t : ℕ => (t:ℚ)) eq
    push_cast at e
    exact e
  have hpos : (0:ℚ) < ∏ p ∈ P, (p:ℚ) := prod_pos fun _ hp => by exact_mod_cast (hP _ hp).1.pos
  have hKq : (0:ℚ) < K := by exact_mod_cast hK
  have factor : ∏ p ∈ P, (1+1/(p:ℚ)) = (∏ p ∈ P, ((p:ℚ)+1))/(∏ p ∈ P, (p:ℚ)) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have h : (0:ℚ) < p := by exact_mod_cast (hP _ hp).1.pos
    field_simp
  rw [factor]
  rw [pow_succ] at hcast
  field_simp
  linarith

private lemma sum_over {X S : Finset ℕ} (dv : ∀ n ∈ X, ∃ z ∈ S, z ∣ n)
    (bound : ∀ z ∈ S, ∀ Y : Finset ℕ, Y ⊆ X → (∀ n ∈ Y, z ∣ n) → ∑ n ∈ Y, W n ≤ 5/(z:ℚ)) :
    ∑ n ∈ X, W n ≤ 5 * ∑ z ∈ S, rho z := by
  classical
  induction S using Finset.induction_on generalizing X with
  | empty =>
    have : X = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn => by simpa using dv n hn
    simp [this]
  | @insert z S nz ih =>
    rw [sum_insert nz,mul_add,show 5*rho z = 5/(z:ℚ) by unfold rho;ring]
    apply cover (fun n => z ∣ n) (fun n => ∃ r ∈ S, r ∣ n) _ (bound z (mem_insert_self _ _))
    · intro Y sub hY
      exact ih hY fun r hr T st => bound r (mem_insert_of_mem hr) T (st.trans sub)
    · intro n hn
      obtain ⟨r,hr,d⟩ := dv n hn
      rcases mem_insert.mp hr with rfl | h
      · exact Or.inl d
      · exact Or.inr ⟨r,h,d⟩

private lemma restrict_supp {S : Finset ℕ} {x y : ℕ} (hx : Supported S [] x) (d : y ∣ x) : Supported S [] y := by
  intro c pc hc
  simpa using hx c pc (dvd_trans hc d)

private lemma smooth_sum {S : Finset ℕ} (large : ∀ z ∈ S, R ≤ z)
    (budget : ∑ z ∈ S, rho z ≤ 6 / 10^11) (T : Finset ℕ)
    (ok : ∀ n ∈ T, 0 < n ∧ Supported S [] n) : ∑ n ∈ T, W n ≤ 5 := by
  classical
  suffices aux : ∀ m : ℕ, ∀ T : Finset ℕ, (∀ n ∈ T, 0 < n ∧ Supported S [] n) →
      (∀ n ∈ T, n ≤ m) → ∑ n ∈ T, W n ≤ 5 from
    aux (T.sup id) T ok (fun _ hn => le_sup (f := id) hn)
  intro m
  induction m with
  | zero =>
    intro T ok le
    have : T = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn => (not_lt.mpr (le n hn)) (ok n hn).1
    simp [this]
  | succ m ih =>
    intro T ok le
    have piece : ∀ d : ℕ, 2 ≤ d → ∀ X : Finset ℕ, X ⊆ T → (∀ n ∈ X, d ∣ n) →
        ∑ n ∈ X, W n ≤ 5 / (d : ℚ) := by
      intro d hd X sub dv
      have data : ∀ n ∈ X.image (· / d), (0 < n ∧ Supported S [] n) ∧ n ≤ m := by
        intro n hn
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
        obtain ⟨hpos,hx'⟩ := ok x (sub hx)
        have eq : x/d*d = x := Nat.div_mul_cancel (dv x hx)
        have pos : 0 < x/d := Nat.div_pos (Nat.le_of_dvd hpos (dv x hx)) (by omega)
        have less := Nat.div_lt_self hpos (show 1 < d by omega)
        exact ⟨⟨pos,restrict_supp hx' ⟨d,eq.symm⟩⟩,Nat.le_of_lt_succ (lt_of_lt_of_le less (le _ (sub hx)))⟩
      exact scaled (by omega : 0 < d) dv (ih _ (fun n hn => (data n hn).1) (fun n hn => (data n hn).2))
    refine le_trans (b := 2 + (5 / 2 + 5 * ∑ z ∈ S, rho z)) ?_ ?_
    · apply cover (fun n => n = 1) (fun n => n ≠ 1) (fun n _ => eq_or_ne n 1)
      · intro X sub one
        have ss : X ⊆ {1} := fun n hn => mem_singleton.mpr (one n hn)
        exact le_trans (sum_le_sum_of_subset_of_nonneg ss (f := W) (fun n _ _ => by unfold W; positivity))
          (by norm_num [W])
      · intro X sub ne
        apply cover (fun n => 2 ∣ n) (fun n => ∃ z ∈ S, z ∣ n)
        · intro n hn
          obtain ⟨p,pp,dv⟩ := Nat.exists_prime_and_dvd (ne n hn)
          rcases (ok n (sub hn)).2 p pp dv with rfl|mem|⟨bad,_⟩
          · exact Or.inl dv
          · exact Or.inr ⟨p,mem,dv⟩
          · simp at bad
        · exact fun Y s => piece 2 (by decide) Y (s.trans sub)
        · intro Y s decomp
          refine sum_over decomp fun z hz Z t => piece z ?_ Z (t.trans (s.trans sub))
          exact (by decide : 2 ≤ R).trans (large z hz)
    · linarith

private lemma dyad_sum {v u : ℕ} (hu : 0 < u) (T : Finset ℕ) (le : ∀ n ∈ T, u ≤ n)
    (form : ∀ n ∈ T, ∃ i : ℕ, n = 2^i * (2*v)) : ∑ n ∈ T, W n ≤ 4 / (u : ℚ) := by
  induction T using Finset.induction_on_min generalizing u with
  | empty => simp; positivity
  | insert n T lt ih =>
    have hn := le n (mem_insert_self n T)
    have pos : 0 < n := by omega
    obtain ⟨i,hi⟩ := form n (mem_insert_self n T)
    have next : ∀ m ∈ T, 2*n ≤ m := by
      intro m hm
      obtain ⟨j,hj⟩ := form m (mem_insert_of_mem hm)
      have big : i+1 ≤ j := by
        by_contra! bad
        apply (not_le_of_gt (lt m hm))
        rw [hi,hj]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      rw [hi,hj,← mul_assoc,← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) big)
    have key := ih (by omega : 0 < 2*n) next (fun m hm => form _ (mem_insert_of_mem hm))
    rw [sum_insert (fun h => (lt_irrefl n) (lt n h))]
    refine le_trans (add_le_add_right key _) (le_trans (b := 4/(n : ℚ)) ?_ ?_)
    · simp only [W,Nat.cast_mul,Nat.cast_ofNat]; exact le_of_eq (by ring)
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hn)

private lemma smooth_tail {S : Finset ℕ} {u : ℕ} (large : ∀ z ∈ S, R ≤ z)
    (budget : ∑ z ∈ S, rho z ≤ 6 / 10^11) (hu : 0 < u)
    (T : Finset ℕ) (ok : ∀ n ∈ T, u < n ∧ 2 ∣ n ∧ Supported S [] n) :
    ∑ n ∈ T, W n ≤ 4 / (u : ℚ) + 300000000 / (M : ℚ) := by
  classical
  apply cover (fun n => ¬∃ z ∈ S, z ∣ n) (fun n => ∃ z ∈ S, z ∣ n) (fun _ _ => (em _).symm)
  · intro X sub ns
    apply dyad_sum (v := 1) hu X (fun n hn => (ok _ (sub hn)).1.le)
    intro n hn
    obtain ⟨gt,even,supp⟩ := ok _ (sub hn)
    obtain ⟨v,hv,eq⟩ := odd_part (fun _ h => by simp at h) (by omega) even supp
      (fun z hz d => ns n hn ⟨z,hz,d⟩) (le_refl n)
    simp [seeds] at hv
    exact hv ▸ eq
  · intro X sub decomp
    refine le_trans (b := 5 * ∑ z ∈ S, rho z) (sum_over decomp ?_) ?_
    · intro z hz Y t dv
      have hp := lt_of_lt_of_le (by decide : 0 < R) (large z hz)
      apply scaled hp dv
      apply smooth_sum large budget
      intro n hn
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
      obtain ⟨gt,_,supp⟩ := ok x (sub (t hx))
      exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (dv x hx)) hp,
        restrict_supp supp ⟨z,(Nat.div_mul_cancel (dv x hx)).symm⟩⟩
    · norm_num [M];linarith

private lemma roots_tail {S : Finset ℕ} {u : ℕ} {H : List ℕ}
    (large : ∀ z ∈ S, R ≤ z) (budget : ∑ z ∈ S, rho z ≤ 6 / 10^11) (hu : 0 < u)
    (T : Finset ℕ) (ok : ∀ n ∈ T, u < n ∧ 2 ∣ n ∧ Supported S H n)
    (unique : ∀ n ∈ T, ∀ m ∈ T, ∀ h ∈ H, h ∣ n → h ∣ m → n = m) :
    ∑ n ∈ T, W n ≤ (2*(H.length : ℚ) + 4) / (u : ℚ) + 300000000 / (M : ℚ) := by
  classical
  rw [add_div,add_assoc]
  apply cover (fun n => ∃ h ∈ H, h ∣ n) (fun n => ¬∃ h ∈ H, h ∣ n) (fun _ _ => em _)
  · intro X sub h
    choose! f mem dv using h
    have card : X.card ≤ H.length := by
      refine le_trans (card_le_card_of_injOn f (t := H.toFinset) ?_ ?_) (List.toFinset_card_le _)
      · exact fun x hx => List.mem_toFinset.mpr (mem _ hx)
      · intro x hx y hy e
        exact unique x (sub hx) y (sub hy) (f x) (mem _ hx) (dv _ hx) (e.symm ▸ dv y hy)
    calc ∑ n ∈ X, W n ≤ ∑ _n ∈ X, 2 / (u : ℚ) := by
            refine sum_le_sum (fun n hn => div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
            exact_mod_cast (ok n (sub hn)).1.le
         _ = 2*(X.card : ℚ) / u := by rw [sum_const,nsmul_eq_mul]; ring
         _ ≤ _ := by gcongr
  · intro X sub ns
    apply smooth_tail large budget hu
    intro n hn
    obtain ⟨gt,even,supp⟩ := ok n (sub hn)
    refine ⟨gt,even,fun c pc dv => ?_⟩
    rcases supp c pc dv with h | h | ⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact (ns n hn ⟨c,h,dv⟩).elim

private structure State (S : Finset ℕ) (H : List ℕ) (lo a b : ℕ) (P : Finset ℕ) : Prop where
  good : ∀ h ∈ H, Nat.Prime h
  simple : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ lo < p+1
  support : ∀ p ∈ P, ∀ c : ℕ, Nat.Prime c → c ∣ p+1 →
    c = 2 ∨ c ∈ S ∨ ((c ∈ P ∨ c ∈ H) ∧ ¬c^2 ∣ p+1)
  unique : ∀ p ∈ P, ∀ q ∈ P, ∀ c : ℕ, (c ∈ P ∨ c ∈ H) → c ∣ p+1 → c ∣ q+1 → p = q
  pos : 0 < a ∧ a < b
  small : (1 - (a : ℚ) / b) * (∏ p ∈ P, A p) < 1
  big : 1 ≤ (1 + 10000 / (M : ℚ)) * (1 - (a : ℚ) / b) * (∏ p ∈ P, A p)

variable {lo a b : ℕ} {H : List ℕ} {P S : Finset ℕ}

private lemma State.even (s : State S H lo a b P) {p : ℕ} (hp : p ∈ P) : 2 ∣ p+1 := by
  obtain ⟨k,h⟩ := (s.simple p hp).1.odd_of_ne_two (s.simple p hp).2.1
  exact ⟨k+1, by omega⟩

private lemma State.lower (s : State S H lo a b P) {p : ℕ} (hp : p ∈ P) :
    max lo (b/a) < p+1 := by
  obtain ⟨ap,ab⟩ := s.pos
  have bp : 0 < b := by omega
  have pp := (s.simple p hp).1.pos
  have aq : (a : ℚ) < b := by exact_mod_cast ab
  have non : 0 ≤ 1 - (a : ℚ) / b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr aq.le)
  have h : (1 - (a : ℚ) / b) * A p < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ non) s.small
    rw [← prod_singleton A p]
    exact prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr hp)
      (fun _ _ => by unfold A; positivity) (fun q _ _ => le_add_of_nonneg_right (by positivity))
  unfold A at h
  field_simp at h
  refine max_lt (s.simple p hp).2.2 ((Nat.div_lt_iff_lt_mul ap).mpr ?_)
  have : (b : ℚ) < ((p : ℚ)+1)*a := by nlinarith
  exact_mod_cast this

private lemma State.remove (s : State S H lo a b P) {p : ℕ} (hp : p ∈ P)
    (first : ∀ q ∈ P, p ≤ q) :
    State S (nextH H (p+1)) (p+1) (a*(p+1)-b) (b*(p+1-1)) (P.erase p) := by
  obtain ⟨ap,ab⟩ := s.pos
  have bp : 0 < b := by omega
  have pp := (s.simple p hp).1.pos
  have gt : b < a*(p+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul ap).mp (lt_of_le_of_lt (le_max_right _ _) (s.lower hp))
  have eq : 1 - (↑(a*(p+1)-b) : ℚ) / ↑(b*(p+1-1)) = (1 - (a : ℚ)/b) * A p := by
    rw [Nat.add_sub_cancel,Nat.cast_sub gt.le]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,A]
    field_simp
    ring
  have cross : (1 - (↑(a*(p+1)-b) : ℚ) / ↑(b*(p+1-1))) * (∏ q ∈ P.erase p, A q) =
      (1 - (a : ℚ)/b) * (∏ q ∈ P, A q) := by rw [eq,mul_assoc,mul_prod_erase _ _ hp]
  constructor
  · intro h hh
    simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at hh
    rcases hh with rfl|⟨mem,_⟩
    · exact (s.simple _ hp).1
    · exact s.good _ mem
  · intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    obtain ⟨pr,n2,_⟩ := s.simple q mem
    exact ⟨pr,n2,by have := first q mem; omega⟩
  · intro q hq c pc d
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    rcases s.support q mem c pc d with h|h|⟨hc,ns⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ⟨?_,ns⟩)
    by_cases e : c = p
    · exact Or.inr (by simp [nextH,e])
    rcases hc with h|h
    · exact Or.inl (mem_erase.mpr ⟨e,h⟩)
    · have notdv : ¬ c ∣ p+1 := fun dv => ne (s.unique _ mem _ hp c (Or.inr h) d dv)
      exact Or.inr (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h,by simpa [Nat.dvd_iff_mod_eq_zero] using notdv⟩))
  · intro q hq r hr c hc
    refine s.unique _ (mem_of_mem_erase hq) _ (mem_of_mem_erase hr) c ?_
    rcases hc with h|h
    · exact Or.inl (mem_of_mem_erase h)
    · simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at h
      rcases h with rfl|⟨h,_⟩
      · exact Or.inl hp
      · exact Or.inr h
  · rw [Nat.add_sub_cancel]
    have := Nat.mul_lt_mul_of_pos_right ab (show 0 < p+1 by omega)
    rw [Nat.mul_add b,Nat.mul_one] at this
    omega
  · rw [cross]; exact s.small
  · rw [mul_assoc,cross,← mul_assoc]; exact s.big

private lemma State.step (s : State S H lo a b P) {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P)
    (d : c ∣ p+1) : 2*c ≤ p+1 := by
  have odd := (s.simple c hc).1.odd_of_ne_two (s.simple c hc).2.1
  have both := (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (s.even hp) d
  exact Nat.le_of_dvd (by omega) both

private lemma State.root (s : State S H lo a b P) {p : ℕ} (hp : p ∈ P)
    (none : ∀ c ∈ P, ¬c ∣ p+1) : Supported S H (p+1) := by
  intro c pc d
  rcases s.support p hp c pc d with h|h|⟨h,ns⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h.resolve_left (fun e => none c e d),ns⟩)

private lemma path_loss (Q : Finset ℕ) (high : ∀ q ∈ Q, 2 ≤ q) :
    1 - (∑ q ∈ Q, W (q+1)) ≤ (∏ q ∈ Q, B q)⁻¹ := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q np ih =>
    specialize ih (fun q hq => high q (mem_insert_of_mem hq))
    have hp : (2 : ℚ) ≤ p := by exact_mod_cast high p (mem_insert_self p Q)
    have eq : (B p)⁻¹ = 1 - W (p+1) := by
      simp only [B,W,inv_div,Nat.cast_add,Nat.cast_one]
      field_simp
      ring
    have pos : 0 ≤ 1 - W (p+1) := by
      rw [← eq]; unfold B
      exact inv_nonneg.mpr (div_nonneg (by positivity) (by linarith))
    rw [sum_insert np,prod_insert np,mul_inv,eq]
    have nn : 0 ≤ ∑ q ∈ Q, W (q+1) := sum_nonneg (fun _ _ => by unfold W; positivity)
    have pn : 0 ≤ W (p+1) := by unfold W; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih pos)
    nlinarith [mul_nonneg pn nn]

private lemma State.loss (s : State S H lo a b P) :
    ∃ T : Finset ℕ,
      (∀ n ∈ T, ∃ p ∈ P, n = p+1 ∧ Supported S H n) ∧
      (a : ℚ) / b ≤ 10000 / (M : ℚ) + ∑ n ∈ T, W n := by
  classical
  have choose : ∀ p : ℕ, ∃ c : ℕ, (c ∈ P → c ∣ p+1) ∧ (c ∉ P → ∀ d ∈ P, ¬d ∣ p+1) := by
    intro p
    by_cases h : ∃ c ∈ P, c ∣ p+1
    · obtain ⟨c,hc,d⟩ := h
      exact ⟨c,fun _ => d,fun e => (e hc).elim⟩
    · exact ⟨2,fun h2 => ((s.simple _ h2).2.1 rfl).elim,fun _ d hd e => h ⟨d,hd,e⟩⟩
  choose f hf using choose
  let Q := P.filter fun p => f p ∉ P
  have high : ∀ p ∈ P, 2 ≤ p := fun p h => (s.simple p h).1.two_le
  have path : (∏ p ∈ P, A p) ≤ ∏ q ∈ Q, B q := by
    refine path_bound f B P.card P rfl (fun p hp => (s.simple p hp).1.pos) ?_ ?_
      (fun p hp => one_add_le_B (high p hp)) ?_
    · intro p hp h
      have := s.step hp h ((hf p).1 h)
      have := high (f p) h
      omega
    · intro p hp q hq h e
      apply s.unique _ hp _ hq (f p) (Or.inl h) ((hf p).1 h)
      rw [e] at h ⊢
      exact (hf q).1 h
    · intro p hp h
      exact B_step (high _ h) (s.step hp h ((hf p).1 h))
  refine ⟨Q.image (· + 1),?_,?_⟩
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨mem,out⟩ := mem_filter.mp hp
    exact ⟨p,mem,rfl,s.root mem ((hf p).2 out)⟩
  · rw [sum_image (fun x _ y _ e => Nat.add_right_cancel e)]
    have ge := path_loss Q (fun q h => high _ (mem_filter.mp h).1)
    obtain ⟨ap,ab⟩ := s.pos
    have bp : 0 < b := by omega
    have mp : 0 < M := by decide
    have non : 0 ≤ 1 - (a : ℚ) / b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by exact_mod_cast ab.le))
    have bpq : 0 < ∏ q ∈ Q, B q := by
      apply prod_pos
      intro q hq
      have h : (2 : ℚ) ≤ q := by exact_mod_cast high q (mem_filter.mp hq).1
      exact div_pos (by positivity) (by linarith)
    have loss : (∏ q ∈ Q, B q)⁻¹ ≤ (1 + 10000 / (M : ℚ)) * (1 - (a : ℚ) / b) := by
      rw [inv_eq_one_div,div_le_iff₀ bpq]
      exact s.big.trans (mul_le_mul_of_nonneg_left path (mul_nonneg (by positivity) non))
    have nn : 0 ≤ (10000 / (M : ℚ)) * ((a : ℚ) / b) := by positivity
    linarith

private lemma roundup {n d : ℕ} (hd : 0 < d) :
    (n : ℚ) / d ≤ ((↑(n/d+1) : ℚ)) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (show n ≤ (n/d+1)*d by rw [mul_comm]; exact (Nat.lt_mul_div_succ n hd).le)

private lemma list_cost (l : List ℕ) (X : Finset ℕ) (sub : ∀ n ∈ X, n ∈ l)
    (pos : ∀ n ∈ X, 0 < n) :
    (∑ n ∈ X, W n) * (M : ℚ) ≤ ((l.map fun n => 2*M/n+1).sum : ℕ) := by
  induction l generalizing X with
  | nil =>
    have : X = ∅ := eq_empty_iff_forall_notMem.mpr (fun n hn => by simpa using sub n hn)
    simp [this]
  | cons n l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    by_cases h : n ∈ X
    · have key := ih (X.erase n) (fun m hm => (List.mem_cons.mp (sub m (mem_of_mem_erase hm))).resolve_left
        (mem_erase.mp hm).1) (fun _ hm => pos _ (mem_of_mem_erase hm))
      rw [← add_sum_erase X W h,add_mul]
      refine add_le_add ?_ key
      have eq : W n * (M : ℚ) = ((↑(2*M) : ℚ)) / n := by unfold W; push_cast; ring
      rw [eq]
      simpa only [Nat.cast_add,Nat.cast_one] using roundup (n := 2*M) (pos n h)
    · refine le_trans (ih X ?_ pos) (le_add_of_nonneg_left (by positivity))
      intro m hm
      exact (List.mem_cons.mp (sub m hm)).resolve_left (fun e => h (e ▸ hm))

private lemma State.threshold (s : State S H lo a b P) (large : ∀ z ∈ S, R ≤ z) (budget : ∑ z ∈ S, rho z ≤ 6 / 10^11)
    {u : ℕ} (hu : 0 < u) (l : List ℕ)
    (contains : ∀ p ∈ P, Supported S H (p+1) → p+1 ≤ u → p+1 ∈ l) :
    a*M/b ≤ tail u H + (l.map fun n => 2*M/n+1).sum := by
  obtain ⟨T,prop,loss⟩ := s.loss
  have mp : 0 < M := by decide
  have bp : 0 < b := lt_trans s.pos.1 s.pos.2
  have ht : ∑ n ∈ T.filter (fun n => u < n), W n ≤
      (2*(H.length : ℚ) + 4) / (u : ℚ) + 300000000 / (M : ℚ) := by
    apply roots_tail large budget hu
    · intro n hn
      obtain ⟨mem,gt⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n mem
      exact ⟨gt,s.even hp,supp⟩
    · intro n hn m hm c hc d e
      obtain ⟨p,hp,rfl,_⟩ := prop n (mem_filter.mp hn).1
      obtain ⟨q,hq,rfl,_⟩ := prop m (mem_filter.mp hm).1
      exact congrArg (·+1) (s.unique p hp q hq c (Or.inr hc) d e)
  have hs : (∑ n ∈ T.filter (fun n => ¬ u < n), W n) * (M : ℚ) ≤
      ((l.map fun n => 2*M/n+1).sum : ℕ) := by
    apply list_cost
    · intro n hn
      obtain ⟨mem,le⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n mem
      exact contains _ hp supp (le_of_not_gt le)
    · intro n hn
      obtain ⟨p,_,rfl,_⟩ := prop n (mem_filter.mp hn).1
      omega
  have tf : ((2*(H.length : ℚ) + 4) / u + 300000000 / (M : ℚ)) * M + 10000 ≤ (tail u H : ℚ) := by
    have h := roundup (n := (2*H.length+4)*M) hu
    unfold tail
    push_cast at h ⊢
    rw [add_mul,div_mul_cancel₀ _ (by positivity : (M : ℚ) ≠ 0),div_mul_eq_mul_div]
    linarith
  have fl : (↑(a*M/b) : ℚ) ≤ (a : ℚ)/b * M := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (a*M) b
  rw [← sum_filter_add_sum_filter_not T (fun n => u < n)] at loss
  have hl := mul_le_mul_of_nonneg_right loss (by positivity : (0 : ℚ) ≤ M)
  have tt := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℚ) ≤ M)
  rw [add_mul,div_mul_cancel₀ _ (by positivity : (M : ℚ) ≠ 0)] at hl
  apply Nat.cast_le (α := ℚ) |>.mp
  rw [Nat.cast_add]
  linarith

private lemma sound (large : ∀ z ∈ S, R ≤ z) (budget : ∑ z ∈ S, rho z ≤ 6 / 10^11) (k : ℕ) (s : State S H lo a b P)
    (pass : scan k H lo a b = true) : False := by
  induction k generalizing H lo a b P with
  | zero => simp [scan] at pass
  | succ k ih =>
    let u := 30*b/a
    let l := roots (max lo (b/a)) u H
    change (decide (0 < u ∧ u < R ∧ tail u H < a*M/b) && l.all (fun n =>
      decide (tail u H + cost l n < a*M/b) || scan k (nextH H n) n (a*n-b) (b*(n-1)))) = true at pass
    obtain ⟨check,branches⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨hu,ur,low⟩ := of_decide_eq_true check
    have inside : ∀ p ∈ P, Supported S H (p+1) → p+1 ≤ u → p+1 ∈ l := by
      intro p hp sup le
      exact root_mem large s.good (s.simple p hp).1
        (s.even hp) sup (s.lower hp) le ur
    have some_small : ∃ p ∈ P, p+1 ≤ u := by
      by_contra! h
      have key := s.threshold large budget hu [] (fun p hp _ le => (not_le_of_gt (h p hp) le).elim)
      exact (not_le_of_gt low) (by simpa using key)
    obtain ⟨q,hq,lq⟩ := some_small
    have ne : P.Nonempty := ⟨q,hq⟩
    let p := P.min' ne
    have hp := P.min'_mem ne
    have first : ∀ r ∈ P, p ≤ r := fun r hr => min'_le P _ hr
    have sup : Supported S H (p+1) := by
      apply s.root hp
      intro c hc d
      have hh := s.step hp hc d
      have := first c hc
      have := (s.simple c hc).1.two_le
      omega
    have mem := inside p hp sup (le_trans (Nat.add_le_add_right (first q hq) 1) lq)
    have branch := List.all_eq_true.mp branches (p+1) mem
    rcases Bool.or_eq_true_iff.mp branch with done | recu
    · apply (not_le_of_gt (of_decide_eq_true done))
      apply s.threshold large budget hu (l.filter (fun n => p+1 ≤ n))
      intro r hr sp le
      exact List.mem_filter.mpr ⟨inside r hr sp le,decide_eq_true (Nat.add_le_add_right (first r hr) 1)⟩
    · exact ih (s.remove hp first) recu

private lemma power_ratio (T : Finset ℕ) (f : ℕ → ℕ)
    (large : ∀ z ∈ T, R ≤ z) (factor : ∀ z ∈ T, 2 ≤ f z)
    (budget : ∑ z ∈ T, rho z ≤ 6 / 10^11) :
    (∏ z ∈ T, (1 + (z:ℚ)^f z)) ≤ (1 + (∑ z ∈ T, rho z)/100000) * ∏ z ∈ T, (z:ℚ)^f z := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    rw [sum_insert hz] at budget
    have nn : 0 ≤ rho z := by unfold rho;positivity
    have bud : ∑ z ∈ T, rho z ≤ 6 / 10^11 := by linarith
    specialize ih (fun q hq => large q (mem_insert_of_mem hq))
      (fun q hq => factor q (mem_insert_of_mem hq)) bud
    have zl : (200000:ℚ) ≤ z := by
      exact_mod_cast (by decide : 200000 ≤ R).trans (large z (mem_insert_self _ _))
    have zp : (1:ℚ) ≤ z := by linarith
    have z0 : (0:ℚ) < z := by linarith
    have key : 200000 ≤ rho z * (z:ℚ)^f z := by
      calc (200000 : ℚ) ≤ z := zl
           _ = rho z * (z:ℚ)^2 := by unfold rho;field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left
             (pow_le_pow_right₀ zp (factor z (mem_insert_self _ _))) nn
    rw [prod_insert hz,prod_insert hz,sum_insert hz]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => by positivity)
    linarith

private lemma squeeze {n m : ℕ} {T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (large : ∀ z ∈ S, R ≤ z)
    (budget : ∑ z ∈ S, rho z ≤ 6 / 10^11) (subset : T ⊆ S)
    (factor : ∀ z ∈ T, 2 ≤ n.factorization z) (hm : 48 ≤ m)
    (eq : (2^m + 1) * (∏ z ∈ T, (1 + z^n.factorization z)) * ∏ p ∈ P, (p + 1) =
      2^(m+1) * (∏ z ∈ T, z^n.factorization z) * ∏ p ∈ P, p) :
    (∏ p ∈ P, A p) < 2 ∧ 2 ≤ (1 + 10000/(M:ℚ)) * ∏ p ∈ P, A p := by
  let K := ∏ z ∈ T, z^n.factorization z
  let K' := ∏ z ∈ T, (1+z^n.factorization z)
  have kp : 0 < K := prod_pos fun z hz => pow_pos
    ((by decide : 0 < R).trans_le (large z (subset hz))) _
  have kq : (0:ℚ) < K := by exact_mod_cast kp
  have kl : K ≤ K' := prod_le_prod' fun _ _ => Nat.le_add_left _ _
  have low : (1:ℚ) ≤ (K':ℚ)/K := (one_le_div kq).mpr (by exact_mod_cast kl)
  have bud : ∑ z ∈ T, rho z ≤ 6 / 10^11 :=
    (sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => by unfold rho; positivity)).trans budget
  have high : (K':ℚ)/K ≤ 1 + (6 / 10^11)/100000 := by
    apply (div_le_iff₀ kq).mpr
    refine le_trans (b := (1 + (∑ z ∈ T, rho z)/100000) * (K:ℚ)) ?_ (by gcongr)
    unfold K K'
    push_cast
    exact power_ratio T _ (fun z hz => large _ (subset hz)) factor bud
  have bound : (1 + 1 / (2:ℚ)^m) * ((K':ℚ)/K) ≤ 1 + 10000/(M:ℚ) := by
    refine le_trans (b := (1 + 1 / (2:ℚ)^48) * (1 + (6 / 10^11)/100000)) ?_ ?_
    · apply mul_le_mul _ high (by positivity) (by positivity)
      exact add_le_add_right (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) hm)) _
    · norm_num [M]
  have gt : 1 < (1 + 1 / (2:ℚ)^m) * ((K':ℚ)/K) := by
    exact one_lt_mul_of_lt_of_le (by simp) low
  have e := abundance hP kp eq
  change (1 + 1 / (2:ℚ)^m) * ((K':ℚ)/K) * (∏ p ∈ P, A p) = 2 at e
  have pos : 0 < ∏ p ∈ P, A p := prod_pos fun _ _ => by unfold A; positivity
  exact ⟨by linarith [mul_lt_mul_of_pos_right gt pos],e.symm.le.trans
    (mul_le_mul_of_nonneg_right bound pos.le)⟩


private def F : Finset ℕ := {3,5,7,19,31,223}

private lemma initial (large : ∀ z ∈ S, R ≤ z) (budget : ∑ z ∈ S, rho z ≤ 6 / 10^11)
    (simple : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ S)
    (sub : F ⊆ P) (floor : ∀ p ∈ P, p ∉ F → 152 ≤ p)
    (reserved : ∀ p ∈ P, ¬223 ∣ p+1)
    (closed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (unique : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p = q)
    (square : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p ∈ P, ¬c*c ∣ p+1)
    (small : (∏ p ∈ P, A p) < 2) (big : 2 ≤ (1 + 10000/(M:ℚ)) * ∏ p ∈ P, A p) : False := by
  have ava : ∀ c ∈ [19,31], c ∈ F := by decide
  have used : ∀ c ∈ F, c ∈ [19,31] ∨ c = 223 ∨ ∃ q ∈ F, c ∣ q+1 := by decide
  have factor : (∏ p ∈ F, A p) = 2 * (1 - (275 : ℚ)/131347) := by
    norm_num [A,F,prod_insert]
  have decomp : (∏ p ∈ P, A p) = 2 * (1 - (275 : ℚ)/131347) * (∏ p ∈ P \ F, A p) := by
    rw [← factor,mul_comm,prod_sdiff sub]
  rw [decomp] at small big
  refine sound large budget 15 (P := P \ F) ?_ certificate
  constructor
  · exact fun h hh => (simple h (sub (ava h hh))).1
  · intro p hp
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    obtain ⟨pr,n2,_⟩ := simple p mem
    exact ⟨pr,n2,Nat.lt_succ_of_le (floor p mem out)⟩
  · intro p hp c pc d
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    by_cases e : c = 2
    · exact Or.inl e
    by_cases ns : c ∈ S
    · exact Or.inr (Or.inl ns)
    refine Or.inr (Or.inr ⟨?_,by simpa [sq] using square c pc e ns p mem⟩)
    by_cases f : c ∈ F
    · rcases used c f with h|rfl|⟨q,hq,dq⟩
      · exact Or.inr h
      · exact (reserved p mem d).elim
      · exact (out ((unique c pc e ns _ mem _ (sub hq) d dq).symm ▸ hq)).elim
    · exact Or.inl (mem_sdiff.mpr ⟨closed c pc e ns p mem d,f⟩)
  · intro p hp q hq c hc
    obtain ⟨pc,nc,ns⟩ := simple c (hc.elim (fun h => (mem_sdiff.mp h).1) (fun h => sub (ava c h)))
    exact unique c pc nc ns _ (mem_sdiff.mp hp).1 _ (mem_sdiff.mp hq).1
  · decide
  · push_cast;linarith
  · push_cast;linarith

end LargeRepeat

open LargeRepeat

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R2_H3_R1.H1 := by
  refine ⟨32000000,?_⟩
  intro n h _ S hS ad cap _ h3 h5 h7 h19 seed dv _ h31 small h223 supplier
  obtain ⟨p,⟨hp,dy,_⟩,pl,_,_,_,de,_⟩ := supplier
  clear * - n h S hS ad cap h3 h5 h7 h19 seed dv h31 small h223 p hp dy pl de
  by_contra! big
  have budget : ∑ z ∈ S, rho z ≤ 6 / 10^11 := by
    have key := capSum S (fun z hz => (ad z hz).2) cap 32000000 big.le
    norm_num at key
    linarith
  have total : ∑ z ∈ S, rho z ≤ 1 / (R:ℚ) := budget.trans (by norm_num [R])
  have large : ∀ z ∈ S, R ≤ z := by
    intro z hz
    have zp := ((hS z).mp hz).1.pos
    have rp : (0:ℚ) < R := by norm_num [R]
    have zq : (0:ℚ) < z := by exact_mod_cast zp
    have bound := (single_le_sum (f := rho) (fun _ _ => by unfold rho; positivity) hz).trans total
    unfold rho at bound
    rw [div_le_div_iff₀ zq rp,one_mul,one_mul] at bound
    exact_mod_cast bound
  have hm : 48 ≤ padicValNat 2 n := by
    obtain ⟨z,hz,d,_⟩ := (seed S (Subset.refl _) (fun z hz => ⟨((hS z).mp hz).1,ad z hz⟩) cap).1
    by_contra! low
    have upper := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show padicValNat 2 n ≤ 32 by clear * - dv low; omega)
    have bad := (large z hz).trans (Nat.le_of_dvd (by positivity) d)
    exact (not_le_of_gt (by decide : 2^32 + 1 < R)) (bad.trans (Nat.add_le_add_right upper 1))
  have nz := h.2.ne'
  have h2 : 2 ∣ n := by
    by_contra nd
    rw [padicValNat.eq_zero_of_not_dvd nd] at hm
    contradiction
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  let T := (n.primeFactors.erase 2).filter (fun p => p ∈ S)
  have simple : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ S := by
    intro p hp
    obtain ⟨e,out⟩ := mem_filter.mp hp
    obtain ⟨ne,mem⟩ := mem_erase.mp e
    exact ⟨Nat.prime_of_mem_primeFactors mem,ne,out⟩
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(simple p hp).1,(simple p hp).2.1⟩
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → n.factorization p = 1 := by
    intro p hp ne out
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    have ge := pr.factorization_pos_of_dvd nz d
    by_contra bad
    exact out ((hS p).mpr ⟨pr,ne,(pr.pow_dvd_iff_le_factorization nz).mpr
      (by clear * - ge bad; omega)⟩)
  have eq := kernel_balance h h2 hs
  have subset : T ⊆ S := fun _ hz => (mem_filter.mp hz).2
  have multiple : ∀ z ∈ T, 2 ≤ n.factorization z := by
    intro z hz
    obtain ⟨pr,_,d⟩ := (hS z).mp (subset hz)
    exact (pr.pow_dvd_iff_le_factorization nz).mp d
  rw [← Nat.factorization_def n Nat.prime_two] at hm
  obtain ⟨low,high⟩ := squeeze hP large budget subset multiple hm eq
  have hk : ∀ c : ℕ, c.Prime → c ∣ ∏ z ∈ T, z^n.factorization z → c ∈ S := by
    intro c pc d
    obtain ⟨z,hz,div⟩ := (Prime.dvd_finsetProd_iff pc.prime _).mp d
    have pr := ((hS z).mp (subset hz)).1
    exact ((Nat.prime_dvd_prime_iff_eq pc pr).mp (pc.dvd_of_dvd_pow div)).symm ▸ subset hz
  obtain ⟨closed,_,unique,_,_,square,_,reserve⟩ := facts hP hk eq
  have pp := Nat.prime_of_mem_primeFactors hp
  have dp := Nat.dvd_of_mem_primeFactors hp
  have ep := pp.factorization_pos_of_dvd nz dp
  have lower := Nat.le_of_dvd ep de
  have ne : p ≠ 2 := ne_of_gt (lt_of_lt_of_le (by decide : 2 < 2100) pl)
  have ps := (hS p).mpr ⟨pp,ne,(pp.pow_dvd_iff_le_factorization nz).mpr
    ((by decide : 2 ≤ 111).trans lower)⟩
  have pt : p ∈ T := mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hp⟩,ps⟩
  have nd : 223 ∉ S := fun e => (by decide : ¬R ≤ 223) (large 223 e)
  have res := reserve 223 (by norm_num) (by decide) nd
    (dvd_trans (by rw [add_comm]; exact dy : 223 ∣ 1+p^n.factorization p)
      (dvd_prod_of_mem (fun z => 1+z^n.factorization z) pt))
  apply LargeRepeat.initial large budget simple _ _ res closed unique square low high
  · intro q hq
    have d : q ∣ n := by
      simp only [F,mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    have pr : q.Prime ∧ q ≠ 2 ∧ q < R := by
      simp only [F,mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [R]
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨pr.2.1,Nat.mem_primeFactors.mpr ⟨pr.1,d,nz⟩⟩,
      fun e => (not_le_of_gt pr.2.2) (large q e)⟩
  · intro q hq out
    obtain ⟨pr,ne,ns⟩ := simple q hq
    have mem := mem_of_mem_erase (mem_filter.mp hq).1
    by_contra! lt
    have alts := small q pr (Nat.dvd_of_mem_primeFactors mem) lt
    simp only [F,mem_insert,mem_singleton] at out
    clear * - out ne alts
    omega
