import OMAReductions.R_mo_478719_R2

/-!
Sharp prediction with bounded support, and its limit.
Source: Dmytro Taranovsky, https://mathoverflow.net/questions/478719
Credit: @damred
The enumeration strategy is Taranovsky's. The one-observation sparse support
idea appears in reductions/mo-478719.R2.lean on main. Other H2 submissions
are in pending batches #261510 and #296184; neither is used here.

Here we solve the stronger finite-support minimax problem first, by peeling
one atom at a time. If the remaining mass is a and its conditional game has
value p, the new value is the minimum over a of 1 - a^n + p*a^(n+1).
The lower and upper bounds match at each support size, not only in the limit.
-/

open OMA.S_mo_478719 Finset
open scoped Cardinal
open scoped Classical

namespace SharpPrediction
noncomputable section

def rate (n : ℕ) : ℝ := n / ((n : ℝ) + 1)

def payoff (n : ℕ) (p a : ℝ) : ℝ := 1 - a ^ n + a ^ (n + 1) * p

def stepValue (n : ℕ) (p : ℝ) : ℝ := payoff n p (rate n / p)

/-- Value with at most m+1 support points, for n positive observations. -/
def value (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => stepValue n (value n m)

variable {n : ℕ} {a p : ℝ}

lemma rate_pos (hn : 0 < n) : 0 < rate n := by unfold rate; positivity

lemma rate_lt_one (n : ℕ) : rate n < 1 := by
  unfold rate
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- Bernoulli's inequality supplies a quadratic remainder at the minimizing mass. -/
lemma payoff_gap (hp : 0 < p) (ha : 0 < a) :
    a ^ n * (p * (rate n / p - a) ^ 2 / a) ≤ payoff n p a - stepValue n p := by
  let u := rate n / p
  have hu : p * u = rate n := mul_div_cancel₀ _ hp.ne'
  have hu0 : 0 ≤ u := by unfold u rate; positivity
  have hv : 0 ≤ 1 - p * u := by rw [hu]; exact sub_nonneg.mpr (rate_lt_one n).le
  have hrel : (n : ℝ) * (1 - p * u) = p * u := by
    rw [hu]
    unfold rate
    field_simp
    ring
  have hb : (1 + n * (u / a - 1)) * a ^ n ≤ u ^ n := by
    have hh := one_add_mul_le_pow (a := u / a - 1)
      (by linarith [div_nonneg hu0 ha.le]) n
    rw [show 1 + (u / a - 1) = u / a by ring, div_pow] at hh
    exact (le_div_iff₀ (pow_pos ha n)).mp hh
  have heq : p * (u - a) ^ 2 / a =
      (1 + n * (u / a - 1)) * (1 - p * u) - (1 - p * a) := by
    field_simp
    linear_combination (a - u) * hrel
  change a ^ n * (p * (u - a) ^ 2 / a) ≤ payoff n p a - payoff n p u
  rw [heq]
  unfold payoff
  rw [pow_succ, pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hb hv]

lemma step_le (hp : 0 < p) (ha : 0 ≤ a) : stepValue n p ≤ payoff n p a := by
  rcases ha.eq_or_lt with he|ha
  · subst a
    cases n with
    | zero => simp [stepValue, payoff, rate]
    | succ n =>
      have hr := rate_lt_one (n+1)
      have hu := rate_pos (Nat.succ_pos n)
      let u := rate (n+1) / p
      have hut : 0 ≤ u := (div_pos hu hp).le
      have hx : u * p = rate (n+1) := div_mul_cancel₀ _ hp.ne'
      change payoff (n+1) p u ≤ _
      unfold payoff
      rw [pow_succ u (n+1), mul_assoc, hx, zero_pow (Nat.succ_ne_zero _),
        zero_pow (Nat.succ_ne_zero _)]
      linarith only [mul_le_mul_of_nonneg_left hr.le (pow_nonneg hut (n+1))]
  · have h := payoff_gap (n := n) hp ha
    exact sub_nonneg.mp (le_trans (by positivity) h)

lemma strict_step (hn : 0 < n) (h : rate n < p) : stepValue n p < p := by
  have hp := (rate_pos hn).trans h
  have hne : rate n / p - 1 ≠ 0 :=
    (sub_neg.mpr ((div_lt_one hp).mpr h)).ne
  have hh := payoff_gap (n := n) hp (show (0:ℝ) < 1 by norm_num)
  have hv : 0 < 1 ^ n * (p * (rate n / p - 1) ^ 2 / 1) := by
    have := sq_pos_of_ne_zero hne
    positivity
  simpa [payoff] using sub_pos.mp (hv.trans_le hh)

lemma value_lower (hn : 0 < n) (m : ℕ) : rate n ≤ value n m := by
  induction m with
  | zero => exact (rate_lt_one n).le
  | succ m ih =>
    have hr := rate_pos hn
    have hp := hr.trans_le ih
    let a := rate n / value n m
    have ha : 0 ≤ a := (div_pos hr hp).le
    have hs : stepValue n (rate n) = rate n := by
      simp [stepValue, div_self hr.ne', payoff]
    rw [value, stepValue]
    calc
      rate n = stepValue n (rate n) := hs.symm
      _ ≤ payoff n (rate n) a := step_le hr ha
      _ ≤ payoff n (value n m) a := by unfold payoff; gcongr

lemma value_upper (hn : 0 < n) (hp : ∀ m : ℕ, p ≤ value n m) : p ≤ rate n := by
  by_contra! h
  have hpos := (rate_pos hn).trans h
  let a := rate n / p
  let δ := p - stepValue n p
  have hδ : 0 < δ := sub_pos.mpr (strict_step hn h)
  have ha : 0 ≤ a := (div_pos (rate_pos hn) hpos).le
  have ha1 : a ≤ 1 := ((div_lt_one hpos).mpr h).le
  have hdrop (m : ℕ) : value n (m+1) + δ ≤ value n m := by
    have hstep := step_le (n := n) ((rate_pos hn).trans_le (value_lower hn m)) ha
    have hprod := mul_le_mul_of_nonneg_right
      (show a ^ (n + 1) ≤ 1 from pow_le_one₀ ha ha1) (sub_nonneg.mpr (hp m))
    rw [value]
    change stepValue n (value n m) + (p - payoff n p a) ≤ value n m
    unfold payoff at hstep ⊢
    linarith only [hstep, hprod]
  have hbd (m : ℕ) : value n m + m * δ ≤ 1 := by
    induction m with
    | zero => simp [value]
    | succ m ih => rw [Nat.cast_succ]; linarith [hdrop m]
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 - p) / δ)
  linarith [hp m, hbd m, (div_lt_iff₀ hδ).mp hm]

variable {X : Type}

def mass (s : Finset X) (w : X → ℝ) : ℝ := ∑ x ∈ s, w x

def initialSet (e : X ≃ ℕ) (l : List X) : Finset X :=
  l.toFinset.biUnion fun x => (range (e x + 1)).image e.symm

def possible (s : Finset X) (g : List X → Finset X) : ℕ → List X → Finset X
  | 0, l => g l
  | n + 1, l => s.biUnion fun x => possible s g n (x :: l)

variable {s : Finset X} {w : X → ℝ} {g : List X → Finset X}
  {l : List X} {z : X} {e : X ≃ ℕ}

lemma mass_nonneg (hw : ∀ x ∈ s, 0 ≤ w x) : 0 ≤ mass s w :=
  sum_nonneg hw

lemma win_le (hw : ∀ x ∈ s, 0 ≤ w x) (g : List X → Finset X)
    (n : ℕ) (l : List X) : win s w g n l ≤ mass s w ^ (n+1) := by
  induction n generalizing l with
  | zero =>
    rw [win, pow_one]
    exact sum_le_sum fun x hx => by split <;> first | exact le_rfl | exact hw x hx
  | succ n ih =>
    rw [win, pow_succ' _ (n+1)]
    calc
      _ ≤ ∑ x ∈ s, w x * mass s w ^ (n+1) :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (ih _) (hw x hx)
      _ = _ := by rw [← sum_mul]; rfl

lemma win_eq (n : ℕ) (hz : z ∈ l) (htop : ∀ x ∈ s, e x ≤ e z) :
    win s w (initialSet e) n l = mass s w ^ (n+1) := by
  induction n generalizing l with
  | zero =>
    rw [win, pow_one]
    apply Finset.sum_ite_of_true
    intro x hx
    apply mem_biUnion.mpr
    refine ⟨z, List.mem_toFinset.mpr hz, mem_image.mpr ?_⟩
    exact ⟨e x, mem_range.mpr (Nat.lt_succ_of_le (htop x hx)), e.symm_apply_apply x⟩
  | succ n ih =>
    rw [win, pow_succ' _ (n+1)]
    calc
      _ = ∑ x ∈ s, w x * mass s w ^ (n+1) :=
        sum_congr rfl fun x _ => by rw [ih (List.mem_cons_of_mem _ hz)]
      _ = _ := by rw [← sum_mul]; rfl

lemma rescale {v : X → ℝ} (hv : ∀ x ∈ s, v x = a * w x)
    (g : List X → Finset X) (n : ℕ) (l : List X) :
    win s v g n l = a ^ (n+1) * win s w g n l := by
  induction n generalizing l with
  | zero =>
    rw [win, win, pow_one, mul_sum]
    apply sum_congr rfl
    intro x hx
    split <;> simp [hv x hx]
  | succ n ih =>
    rw [win, win, mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [hv x hx, ih, pow_succ _ (n + 1)]
    ring

/-- Win mass when histories that include the new atom always succeed,
and histories omitting it never guess it. No normalization is needed. -/
def peeled (s : Finset X) (w : X → ℝ) (g : List X → Finset X)
    (z : X) (n : ℕ) (l : List X) : ℝ :=
  mass (insert z s) w ^ (n+1) - mass (insert z s) w * mass s w ^ n + win s w g n l

lemma peeled_zero (s : Finset X) (w : X → ℝ) (g : List X → Finset X)
    (z : X) (l : List X) : peeled s w g z 0 l = win s w g 0 l := by
  simp [peeled]

lemma peeled_succ (hz : z ∉ s) (w : X → ℝ) (g : List X → Finset X)
    (n : ℕ) (l : List X) :
    peeled s w g z (n+1) l =
      w z * mass (insert z s) w ^ (n+1) +
        ∑ x ∈ s, w x * peeled s w g z n (x :: l) := by
  unfold peeled
  rw [win]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    ← sum_mul]
  unfold mass
  rw [sum_insert hz]
  rw [pow_succ _ (n+1), pow_succ _ n, pow_succ (∑ x ∈ s, w x) n]
  ring

lemma peeled_lower (hz : z ∉ s) (hw : ∀ x ∈ insert z s, 0 ≤ w x)
    (htop : ∀ x ∈ insert z s, e x ≤ e z) (n : ℕ) (l : List X) :
    peeled s w (initialSet e) z n l ≤ win (insert z s) w (initialSet e) n l := by
  induction n generalizing l with
  | zero =>
    rw [peeled_zero, win, win, sum_insert hz]
    exact le_add_of_nonneg_left (by split; exact hw z (mem_insert_self _ _); exact le_rfl)
  | succ n ih =>
    rw [peeled_succ hz, win, sum_insert hz, win_eq n (List.mem_cons_self ..) htop]
    exact add_le_add le_rfl (sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (ih _) (hw x (mem_insert_of_mem hx)))

lemma peeled_upper (hz : z ∉ s) (hw : ∀ x ∈ insert z s, 0 ≤ w x)
    (hs : z ∉ possible s g n l) :
    win (insert z s) w g n l ≤ peeled s w g z n l := by
  induction n generalizing l with
  | zero =>
    rw [possible] at hs
    rw [peeled_zero, win, win, sum_insert hz, if_neg hs, zero_add]
  | succ n ih =>
    rw [peeled_succ hz, win, sum_insert hz]
    refine add_le_add (mul_le_mul_of_nonneg_left (win_le hw g _ _) (hw _ (mem_insert_self _ _))) ?_
    apply sum_le_sum
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (hw _ (mem_insert_of_mem hx))
    apply ih
    intro he
    exact hs (by rw [possible]; exact mem_biUnion.mpr ⟨x, hx, he⟩)

lemma payoff_homogeneous {b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ (n + 1) * stepValue n p ≤
      b ^ (n + 1) - b * a ^ n + a ^ (n + 1) * p := by
  rcases (ha.trans hab).eq_or_lt with he|hb
  · have hae : a = 0 := by linarith
    simp [hae, ← he]
  · have hs := step_le (n := n) hp (div_nonneg ha hb.le)
    refine (mul_le_mul_of_nonneg_left hs (pow_nonneg hb.le (n+1))).trans (le_of_eq ?_)
    unfold payoff
    rw [div_pow, div_pow, pow_succ b n]
    field_simp

/-- The order strategy guarantees the stated minimax value against
every distribution on m+1 points, even when some weights vanish. -/
lemma prefix_guarantee (hn : 0 < n) (e : X ≃ ℕ) {m : ℕ} (hc : s.card = m + 1)
    (hw : ∀ x ∈ s, 0 ≤ w x) :
    mass s w ^ (n + 1) * value n m ≤ win s w (initialSet e) n [] := by
  induction m generalizing s with
  | zero =>
    obtain ⟨x, rfl⟩ := card_eq_one.mp hc
    cases n with
    | zero => omega
    | succ n =>
      have ht : ∀ y ∈ ({x} : Finset X), e y ≤ e x := by simp
      rw [value, mul_one, win, sum_singleton, win_eq n (List.mem_cons_self ..) ht,
        pow_succ' _ (n + 1)]
      simp [mass]
  | succ m ih =>
    obtain ⟨z, hz,ht⟩ := s.exists_max_image e (card_pos.mp (by omega))
    let t := s.erase z
    have hzt : z ∉ t := notMem_erase _ _
    have hts : insert z t = s := insert_erase hz
    have htw : ∀ x ∈ t, 0 ≤ w x := fun x hx => hw x (mem_of_mem_erase hx)
    have htc : t.card = m + 1 := by rw [show t = s.erase z from rfl, card_erase_of_mem hz, hc]; omega
    have hmass : mass t w ≤ mass s w := by
      conv_rhs => rw [← hts]
      unfold mass
      rw [sum_insert hzt]
      exact le_add_of_nonneg_left (hw z hz)
    have hpeel := peeled_lower hzt (w := w) (e := e) (hts.symm ▸ hw)
      (hts.symm ▸ ht) n []
    unfold peeled at hpeel
    rw [hts] at hpeel
    rw [value]
    exact (payoff_homogeneous ((rate_pos hn).trans_le (value_lower hn m))
      (mass_nonneg htw) hmass).trans ((add_le_add le_rfl (ih htc htw)).trans hpeel)

/-- Place a new atom outside all predictions from old histories. Its
mass is chosen optimally, and the previous distribution is rescaled. -/
lemma sparse_adversary [Infinite X] (hn : 0 < n) (g : List X → Finset X) (m : ℕ) :
    ∃ (s : Finset X) (w : X → ℝ), s.card = m + 1 ∧ (∀ x ∈ s, 0 ≤ w x) ∧
      mass s w = 1 ∧ win s w g n [] ≤ value n m := by
  induction m with
  | zero =>
    obtain ⟨z, _⟩ := (∅ : Finset X).exists_notMem
    have hw : ∀ x ∈ ({z} : Finset X), 0 ≤ (fun _ : X => (1:ℝ)) x := by simp
    refine ⟨{z}, fun _ => 1, by simp, hw, by simp [mass], ?_⟩
    simpa [mass, value] using win_le hw g n []
  | succ m ih =>
    obtain ⟨s,w,hc,hw,hm,hwin⟩ := ih
    obtain ⟨z,hz⟩ := (s ∪ possible s g n []).exists_notMem
    have hz0 : z ∉ s := fun h => hz (mem_union_left _ h)
    have havoid : z ∉ possible s g n [] := fun h => hz (mem_union_right _ h)
    let a := rate n / value n m
    have hv := (rate_pos hn).trans_le (value_lower hn m)
    have ha : 0 < a := div_pos (rate_pos hn) hv
    have ha1 : a ≤ 1 := (div_le_one hv).mpr (value_lower hn m)
    let v := fun x => if x = z then 1 - a else a * w x
    have he : ∀ x ∈ s, v x = a * w x := by
      intro x hx
      exact if_neg (show x ≠ z from fun h => hz0 (h ▸ hx))
    have hnew : ∀ x ∈ insert z s, 0 ≤ v x := by
      intro x hx
      rcases mem_insert.mp hx with h|h
      · subst x; simpa [v] using sub_nonneg.mpr ha1
      · rw [he x h]; exact mul_nonneg ha.le (hw x h)
    have hm' : mass s v = a := by
      unfold mass at hm ⊢
      rw [sum_congr rfl he, ← mul_sum, hm, mul_one]
    have hm'' : mass (insert z s) v = 1 := by
      unfold mass at hm' ⊢
      rw [sum_insert hz0, hm', show v z = 1 - a by simp [v]]
      ring
    refine ⟨insert z s, v, by rw [card_insert_of_notMem hz0, hc], hnew, hm'', ?_⟩
    apply (peeled_upper hz0 hnew havoid).trans
    unfold peeled
    rw [hm'', hm', rescale he, one_pow, one_mul, value]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hwin (pow_nonneg ha.le _))

/-- The extra statement: optimal success probability at each support size,
with matching upper and lower bounds even for adversarial real weights. -/
theorem finite_minimax [Infinite X] (hn : 0 < n) (e : X ≃ ℕ) (m : ℕ) :
    IsGreatest {p : ℝ | ∃ g : List X → Finset X,
      ∀ (s : Finset X) (w : X → ℝ), s.card = m + 1 → (∀ x ∈ s, 0 ≤ w x) →
        mass s w = 1 → p ≤ win s w g n []} (value n m) := by
  constructor
  · refine ⟨initialSet e, ?_⟩
    intro s w hc hw hm
    simpa only [hm, one_pow, one_mul] using prefix_guarantee hn e hc hw
  · rintro p ⟨g, hg⟩
    obtain ⟨s,w,hc,hw,hm,hwin⟩ := sparse_adversary hn g m
    exact (hg s w hc hw hm).trans hwin

lemma unbounded_support [Infinite X] (hn : 0 < n) (e : X ≃ ℕ) :
    IsLUB (guarantees X n) (rate n) := by
  apply IsGreatest.isLUB
  constructor
  · refine ⟨initialSet e, ?_⟩
    intro s w hw hm
    have hc : s.card ≠ 0 := by
      intro he
      simp [card_eq_zero.mp he] at hm
    have hs : s.card = (s.card - 1) + 1 := by omega
    refine (value_lower hn (s.card - 1)).trans ?_
    have h := prefix_guarantee hn e hs hw
    simpa only [mass, hm, one_pow, one_mul] using h
  · rintro p ⟨g,hg⟩
    apply value_upper hn
    intro m
    exact (finite_minimax hn e m).2
      ⟨g, fun s w _ hw hm => hg s w hw hm⟩

lemma zero_observations (X : Type) [Infinite X] : IsLUB (guarantees X 0) 0 := by
  apply IsGreatest.isLUB
  constructor
  · refine ⟨fun _ => ∅, ?_⟩
    intro s w _ _
    simp [win]
  · rintro p ⟨g,hg⟩
    obtain ⟨x,hx⟩ := (g []).exists_notMem
    simpa [win, hx] using hg {x} (fun _ => 1) (by simp) (by simp)

end
end SharpPrediction

theorem OMA.solution : OMA.R_mo_478719_R2.H2 := by
  intro n X _ hc
  obtain ⟨e⟩ := Cardinal.eq.mp (show Cardinal.mk X = Cardinal.mk ℕ by
    rw [hc, Cardinal.aleph_zero, Cardinal.mk_nat])
  let : Infinite X := Infinite.of_injective e.symm e.symm.injective
  by_cases hn : n = 0
  · subst n
    simpa using SharpPrediction.zero_observations X
  · exact SharpPrediction.unbounded_support (Nat.pos_of_ne_zero hn) e
