import FormalConjectures.ErdosProblems.«329»

section
open Filter Finset

private def Sid (Q : ℕ → Prop) : Prop := ∀ a b c d, Q a → Q b → Q c → Q d → a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

private lemma cb (p : ℕ) (hp : 1 ≤ p) (S B : ℕ → Prop) (hS : ∀ x, S x → x < p)
    (hB : ∀ x, B x → 2 * p ^ 2 ≤ x ∧ x + p + 1 ≤ 4 * p ^ 2) (hgap : ∀ x y, B x → B y → x < y + p → y < x + p → x = y)
    (sS : Sid S) (sB : Sid B) : Sid (fun x => S x ∨ B x) := by
  have hpp : p ≤ p ^ 2 := by nlinarith
  intro a b c d ha hb hc hd h
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> rcases hd with hd | hd
  all_goals first | exact sS _ _ _ _ ha hb hc hd h | exact sB _ _ _ _ ha hb hc hd h | skip
  all_goals
    try have ha' := hS _ ha
    try have ha' := hB _ ha
    try have hb' := hS _ hb
    try have hb' := hB _ hb
    try have hc' := hS _ hc
    try have hc' := hB _ hc
    try have hd' := hS _ hd
    try have hd' := hB _ hd
    try have e1 := hgap a c ha hc (by omega) (by omega)
    try have e2 := hgap a d ha hd (by omega) (by omega)
    try have e3 := hgap b c hb hc (by omega) (by omega)
    try have e4 := hgap b d hb hd (by omega) (by omega)
    generalize p ^ 2 = q at *; omega

private def pt (p k : ℕ) := 2 * p ^ 2 + 2 * p * k + k ^ 2 % p
private def blk (p x : ℕ) : Prop := ∃ k < p, x = pt p k

private lemma bb (p : ℕ) (hp : 1 ≤ p) (x : ℕ) (h : blk p x) : 2 * p ^ 2 ≤ x ∧ x + p + 1 ≤ 4 * p ^ 2 := by
  obtain ⟨k, hk, rfl⟩ := h; have := Nat.mod_lt (k ^ 2) (by omega : 0 < p); have : p * (k + 1) ≤ p * p := Nat.mul_le_mul_left _ hk; unfold pt; exact ⟨by omega, by nlinarith⟩

private lemma pg {p k l : ℕ} (hp : 0 < p) (h : k < l) : pt p k + p ≤ pt p l := by
  have := Nat.mod_lt (k ^ 2) hp; have hstep := Nat.mul_le_mul_left (2 * p) (Nat.succ_le_of_lt h)
  simp only [Nat.succ_eq_add_one, mul_add, mul_one] at hstep; unfold pt; omega

private lemma bg (p : ℕ) (hp : 1 ≤ p) (x y : ℕ) (hx : blk p x) (hy : blk p y) (h1 : x < y + p) (h2 : y < x + p) : x = y := by
  obtain ⟨k, _, rfl⟩ := hx; obtain ⟨l, _, rfl⟩ := hy
  rcases lt_trichotomy k l with h | rfl | h
  · exact (not_lt_of_ge (pg hp h) h2).elim
  · rfl
  · exact (not_lt_of_ge (pg hp h) h1).elim

private lemma bs (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : Sid (blk p) := by
  haveI := Fact.mk hp
  intro a b c d ⟨k1, hk1, ha⟩ ⟨k2, hk2, hb⟩ ⟨k3, hk3, hc⟩ ⟨k4, hk4, hd⟩ h
  subst ha hb hc hd; have hp0 : 0 < p := hp.pos
  have r1 := Nat.mod_lt (k1 ^ 2) hp0; have r2 := Nat.mod_lt (k2 ^ 2) hp0; have r3 := Nat.mod_lt (k3 ^ 2) hp0; have r4 := Nat.mod_lt (k4 ^ 2) hp0
  generalize hR1 : k1 ^ 2 % p = R1 at *; generalize hR2 : k2 ^ 2 % p = R2 at *; generalize hR3 : k3 ^ 2 % p = R3 at *; generalize hR4 : k4 ^ 2 % p = R4 at *
  have pk : R1 + R2 + (2 * p) * (k1 + k2) = R3 + R4 + (2 * p) * (k3 + k4) := by unfold pt at h; simp only [mul_add]; omega
  have hs : k1 + k2 = k3 + k4 := by
    simpa only [Nat.add_mul_div_left, Nat.div_eq_of_lt (by omega : R1 + R2 < 2 * p),
      Nat.div_eq_of_lt (by omega : R3 + R4 < 2 * p), zero_add, show 0 < 2 * p by omega] using congrArg (· / (2 * p)) pk
  have hr : R1 + R2 = R3 + R4 := by rw [hs] at pk; omega
  subst hR1 hR2 hR3 hR4
  have e1 : ((k1 : ZMod p) + k2) = k3 + k4 := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hs
  have e2 : ((k1 : ZMod p) ^ 2 + k2 ^ 2) = k3 ^ 2 + k4 ^ 2 := by simpa only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ZMod p) hr
  have two : (2 : ZMod p) ≠ 0 := fun h0 => by
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).1 this); have := hp.two_le; omega
  have hab : (k1 : ZMod p) * k2 = k3 * k4 := mul_left_cancel₀ two (by linear_combination ((k1 : ZMod p) + k2 + k3 + k4) * e1 - e2)
  have inj {i j} (hi : i < p) (hj : j < p) (e : (i : ZMod p) = j) : i = j := by have := congrArg ZMod.val e; rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this
  rcases mul_eq_zero.1 (show ((k1 : ZMod p) - k3) * (k1 - k4) = 0 by linear_combination (k1 : ZMod p) * e1 - hab) with h0 | h0
  · rw [inj hk1 hk3 (sub_eq_zero.1 h0), inj hk2 hk4 (by linear_combination e1 - h0)]; exact .inl ⟨rfl, rfl⟩
  · rw [inj hk1 hk4 (sub_eq_zero.1 h0), inj hk2 hk3 (by linear_combination e1 - h0)]; exact .inr ⟨rfl, rfl⟩

private noncomputable def P : ℕ → ℕ
  | 0 => 3
  | n + 1 => Classical.choose (Nat.exists_infinite_primes (4 * P n ^ 2 + 1))

private lemma Ps (n : ℕ) : 4 * P n ^ 2 + 1 ≤ P (n + 1) ∧ (P (n + 1)).Prime := Classical.choose_spec (Nat.exists_infinite_primes _)
private lemma Pp : ∀ n, (P n).Prime | 0 => Nat.prime_three | n + 1 => (Ps n).2
private lemma P3 : ∀ n, 3 ≤ P n | 0 => le_rfl | n + 1 => by have := (Ps n).1; have := P3 n; nlinarith
private lemma Pm : Monotone P := monotone_nat_of_le_succ fun n => by have := (Ps n).1; have := P3 n; nlinarith
private lemma Pn : ∀ n, n ≤ P n | 0 => Nat.zero_le _ | n + 1 => by have := (Ps n).1; have := Pn n; nlinarith

private lemma sl (m : ℕ) : Sid (fun x => ∃ n ≤ m, blk (P n) x) := by
  induction m with
  | zero =>
    have : (fun x => ∃ n ≤ 0, blk (P n) x) = blk (P 0) := funext fun x => propext ⟨fun ⟨n, hn, h⟩ => (by omega : n = 0) ▸ h, fun h => ⟨0, le_rfl, h⟩⟩
    rw [this]; exact bs _ (Pp 0) (by have := P3 0; omega)
  | succ m ih =>
    have h1 : 1 ≤ P (m + 1) := by have := P3 (m + 1); omega
    have hc := cb (P (m + 1)) h1 _ _
      (fun x ⟨n, hn, hx⟩ => by
        have := (bb _ (by have := P3 n; omega) x hx).2
        have := lt_of_lt_of_le (by have := (Ps n).1; omega : 4 * P n ^ 2 < P (n + 1)) (Pm (show n + 1 ≤ m + 1 by omega))
        omega)
      (bb _ h1) (bg _ h1) ih (bs _ (Pp _) (by have := P3 (m + 1); omega))
    have cv x : (∃ n ≤ m + 1, blk (P n) x) → (∃ n ≤ m, blk (P n) x) ∨ blk (P (m + 1)) x := fun ⟨n, hn, h⟩ =>
      if hnm : n ≤ m then .inl ⟨n, hnm, h⟩ else .inr ((by omega : n = m + 1) ▸ h)
    exact fun a b c d ha hb hc' hd h => hc a b c d (cv _ ha) (cv _ hb) (cv _ hc') (cv _ hd) h

private def A : Set ℕ := {x | ∃ n, blk (P n) x}

private lemma As : IsSidon A := fun i1 ⟨n1, h1⟩ j1 ⟨n2, h2⟩ i2 ⟨n3, h3⟩ j2 ⟨n4, h4⟩ h =>
  sl (max (max n1 n2) (max n3 n4)) i1 i2 j1 j2 ⟨n1, by omega, h1⟩ ⟨n3, by omega, h3⟩ ⟨n2, by omega, h2⟩ ⟨n4, by omega, h4⟩ h

private lemma sb (B : Set ℕ) (hB : IsSidon B) (N : ℕ) : Erdos329.sqrtPartialDensity B N ≤ 3 := by
  unfold Erdos329.sqrtPartialDensity
  have hfin : (B ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  rw [Set.ncard_eq_toFinset_card _ hfin]; set s := hfin.toFinset with hs
  have hmem x : x ∈ s ↔ x ∈ B ∧ 1 ≤ x ∧ x ≤ N := by rw [hs, Set.Finite.mem_toFinset]; simp
  have hcard : #s.offDiag ≤ #(Icc (-(N : ℤ)) N) := card_le_card_of_injOn (fun q : ℕ × ℕ => (q.2 : ℤ) - q.1)
    (fun q hq => by rw [mem_coe, mem_offDiag] at hq; simp only [mem_coe, mem_Icc]; have := (hmem _).1 hq.1; have := (hmem _).1 hq.2.1; constructor <;> omega)
    (fun q hq q' hq' e => by
      simp only [mem_coe, mem_offDiag] at hq hq'; simp only at e; have e' : q.2 + q'.1 = q'.2 + q.1 := by omega
      rcases hB q.2 ((hmem _).1 hq.2.1).1 q'.2 ((hmem _).1 hq'.2.1).1 q'.1 ((hmem _).1 hq'.1).1 q.1 ((hmem _).1 hq.1).1 e' with ⟨x1, x2⟩ | ⟨x1, x2⟩
      · exact Prod.ext x2.symm x1
      · exact absurd x1.symm hq.2.2)
  rw [offDiag_card, Int.card_Icc] at hcard; have hk : #s * #s ≤ 2 * N + 1 + #s := by omega
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hk2 : #s ^ 2 ≤ 9 * N := by rcases le_or_gt #s 3 with h3 | h3 <;> nlinarith
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hN))]
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
  have hk3 : ((#s : ℝ)) ^ 2 ≤ 9 * (N : ℝ) := by exact_mod_cast hk2
  have hk0 : (0 : ℝ) ≤ #s := by positivity
  nlinarith [Real.sqrt_nonneg (N : ℝ)]

private lemma dn (n : ℕ) : 1 / 2 ≤ Erdos329.sqrtPartialDensity A (4 * P n ^ 2) := by
  unfold Erdos329.sqrtPartialDensity; set p := P n; have hp3 : 3 ≤ p := P3 n; let f := pt p
  have finj : Function.Injective f := (show StrictMono f from fun k l h => (Nat.lt_add_of_pos_right (by omega : 0 < p)).trans_le (pg (by omega) h)).injective
  have hfin : (A ∩ Set.Icc 1 (4 * p ^ 2)).Finite := (Set.finite_Icc _ _).subset Set.inter_subset_right
  have hsub : (((range p).image f : Finset ℕ) : Set ℕ) ⊆ A ∩ Set.Icc 1 (4 * p ^ 2) := fun x hx => by
    simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio] at hx; obtain ⟨k, hk, rfl⟩ := hx
    have hb : blk p (f k) := ⟨k, hk, rfl⟩; have := bb p (by omega) _ hb
    have : 1 ≤ p ^ 2 := by nlinarith
    exact ⟨⟨n, hb⟩, by omega, by omega⟩
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, card_image_of_injective _ finj, card_range] at hle
  have hsq : Real.sqrt ((4 * p ^ 2 : ℕ) : ℝ) = 2 * p := by rw [show ((4 * p ^ 2 : ℕ) : ℝ) = (2 * p) ^ 2 by push_cast; ring]; exact Real.sqrt_sq (by positivity)
  rw [hsq, le_div_iff₀ (by positivity)]
  have : (p : ℝ) ≤ (A ∩ Set.Icc 1 (4 * p ^ 2)).ncard := by exact_mod_cast hle
  linarith

theorem OMA.solution : type_of% @Erdos329.erdos_329.variants.lower_bound :=
  ⟨A, As, le_limsup_of_frequently_le (Filter.frequently_atTop.2 fun a => ⟨4 * P a ^ 2, by have := Pn a; nlinarith, dn a⟩) (isBoundedUnder_of ⟨3, fun N => sb _ As N⟩)⟩

end
