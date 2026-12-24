import OMAStatements.S_mse2060312_binary_transversal_sums
-- Upstream: lefttosolve statements/mse2060312-binary-transversal-sums.lean (declaration OMA.S_mse2060312_binary_transversal_sums.main)
-- Credit: @TataSatyaPratheek
-- Idea: induction on k, splitting residues by their lowest bit; strengthened claim: the sums form a full
-- coset of 2ℤ/2^{k+1}ℤ whose parity is (Σα + Σβ) mod 2, where a_r = r + 2^k α_r. (Own argument.)

namespace OMA.BinTransversal

/-- `π` solves the level-`N` problem for lift data `α β` (elements `r + N * α r`). -/
def Good (N : ℕ) (α β π : ℕ → ℕ) : Prop :=
  (∀ r < N, π r < N) ∧ (∀ r < N, ∀ r' < N, π r = π r' → r = r') ∧
  (∀ r < N, ∀ r' < N, r + N * α r + (π r + N * β (π r)) ≡
      r' + N * α r' + (π r' + N * β (π r')) [MOD 2 * N] → r = r') ∧
  (∀ r < N, (r + N * α r + (π r + N * β (π r))) % 2 = (∑ s ∈ Finset.range N, (α s + β s)) % 2)

lemma sum_split (g : ℕ → ℕ) (N : ℕ) :
    Finset.sum (Finset.range (2 * N)) g = ∑ t ∈ Finset.range N, (g (2 * t) + g (2 * t + 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

lemma cancel2 {M X Y e : ℕ} (h : 2 * X + e ≡ 2 * Y + e [MOD 2 * M]) : X ≡ Y [MOD M] :=
  Nat.ModEq.mul_left_cancel' two_ne_zero (Nat.ModEq.add_right_cancel' e h)

lemma mod2 {M X Y : ℕ} (h : X ≡ Y [MOD 2 * M]) : X % 2 = Y % 2 :=
  Nat.ModEq.of_dvd (Dvd.intro M rfl) h

lemma base (α β : ℕ → ℕ) : Good 1 α β id := by
  refine ⟨fun r hr => hr, fun r hr r' hr' _ => by omega, fun r hr r' hr' _ => by omega, ?_⟩
  intro r hr
  obtain rfl : r = 0 := by omega
  simp

lemma step (N : ℕ) (h : ∀ α β : ℕ → ℕ, ∃ π, Good N α β π) (α β : ℕ → ℕ) :
    ∃ π, Good (2 * N) α β π := by
  obtain ⟨e, he⟩ : ∃ e, e = (∑ s ∈ Finset.range (2 * N), (α s + β s)) % 2 := ⟨_, rfl⟩
  have he2 : e < 2 := by rw [he]; exact Nat.mod_lt _ (by norm_num)
  obtain ⟨f, hef⟩ : ∃ f, e + f = 1 := ⟨1 - e, by omega⟩
  obtain ⟨π0, h0r, h0i, h0s, h0p⟩ := h (fun t => α (2 * t)) (fun t => β (2 * t + e))
  obtain ⟨π1, h1r, h1i, h1s, h1p⟩ := h (fun t => α (2 * t + 1)) (fun t => β (2 * t + f))
  have hsum : (∑ s ∈ Finset.range (2 * N), (α s + β s)) =
      (∑ t ∈ Finset.range N, (α (2 * t) + β (2 * t + e))) +
        (∑ t ∈ Finset.range N, (α (2 * t + 1) + β (2 * t + f))) := by
    rw [sum_split (fun s => α s + β s), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · obtain rfl : f = 1 := by omega
      simp only [add_zero]
      try ring
    · obtain rfl : f = 0 := by omega
      simp only [add_zero]
      try ring
  let π : ℕ → ℕ := fun r => if r % 2 = 0 then 2 * π0 (r / 2) + e else 2 * π1 (r / 2) + f
  have hev : ∀ t, π (2 * t) = 2 * π0 t + e := by
    intro t
    show (if (2 * t) % 2 = 0 then 2 * π0 ((2 * t) / 2) + e else 2 * π1 ((2 * t) / 2) + f) = _
    rw [if_pos (by omega), show 2 * t / 2 = t by omega]
  have hod : ∀ t, π (2 * t + 1) = 2 * π1 t + f := by
    intro t
    show (if (2 * t + 1) % 2 = 0 then 2 * π0 ((2 * t + 1) / 2) + e
      else 2 * π1 ((2 * t + 1) / 2) + f) = _
    rw [if_neg (by omega), show (2 * t + 1) / 2 = t by omega]
  have vev : ∀ t, 2 * t + 2 * N * α (2 * t) + (π (2 * t) + 2 * N * β (π (2 * t))) =
      2 * (t + N * α (2 * t) + (π0 t + N * β (2 * π0 t + e))) + e := by
    intro t; rw [hev]; ring
  have vod : ∀ t, 2 * t + 1 + 2 * N * α (2 * t + 1) + (π (2 * t + 1) + 2 * N * β (π (2 * t + 1))) =
      2 * (t + N * α (2 * t + 1) + (π1 t + N * β (2 * π1 t + f)) + f) + e := by
    intro t; rw [hod]
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · obtain rfl : f = 1 := by omega
      ring
    · obtain rfl : f = 0 := by omega
      ring
  have p0 : ∀ t < N, (t + N * α (2 * t) + (π0 t + N * β (2 * π0 t + e))) % 2 =
      (∑ t ∈ Finset.range N, (α (2 * t) + β (2 * t + e))) % 2 := fun t ht => h0p t ht
  have p1 : ∀ t < N, (t + N * α (2 * t + 1) + (π1 t + N * β (2 * π1 t + f))) % 2 =
      (∑ t ∈ Finset.range N, (α (2 * t + 1) + β (2 * t + f))) % 2 := fun t ht => h1p t ht
  refine ⟨π, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' r
    · rw [hev]; have := h0r t (by omega); omega
    · rw [hod]; have := h1r t (by omega); omega
  · intro r hr r' hr' hrr
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' r <;> obtain ⟨t', rfl | rfl⟩ := Nat.even_or_odd' r'
    · rw [hev, hev] at hrr
      have := h0i t (by omega) t' (by omega) (by omega); omega
    · rw [hev, hod] at hrr; omega
    · rw [hod, hev] at hrr; omega
    · rw [hod, hod] at hrr
      have := h1i t (by omega) t' (by omega) (by omega); omega
  · intro r hr r' hr' hm
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' r <;> obtain ⟨t', rfl | rfl⟩ := Nat.even_or_odd' r'
    · rw [vev, vev] at hm
      have := h0s t (by omega) t' (by omega) (cancel2 hm); omega
    · rw [vev, vod] at hm
      have h2 := mod2 (cancel2 hm)
      have := p0 t (by omega); have := p1 t' (by omega); omega
    · rw [vod, vev] at hm
      have h2 := mod2 (cancel2 hm)
      have := p1 t (by omega); have := p0 t' (by omega); omega
    · rw [vod, vod] at hm
      have := h1s t (by omega) t' (by omega) (Nat.ModEq.add_right_cancel' f (cancel2 hm)); omega
  · intro r hr
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' r
    · rw [vev]; omega
    · rw [vod]; omega

lemma key (k : ℕ) : ∀ α β : ℕ → ℕ, ∃ π, Good (2 ^ k) α β π := by
  induction k with
  | zero => intro α β; exact ⟨id, by simpa using base α β⟩
  | succ k ih =>
    intro α β
    rw [pow_succ, mul_comm]
    exact step _ ih α β

open OMA.S_mse2060312_binary_transversal_sums in
lemma rep (k r : ℕ) (hr : r < 2 ^ k) (x : ZMod (2 ^ (k + 1))) (hx : reduce k x = (r : ZMod (2 ^ k))) :
    x = ((r + 2 ^ k * (x.val / 2 ^ k) : ℕ) : ZMod (2 ^ (k + 1))) := by
  haveI : NeZero (2 ^ (k + 1)) := ⟨by positivity⟩
  have h1 : (x.val : ZMod (2 ^ k)) = (r : ZMod (2 ^ k)) := by
    rw [← hx, ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [ZMod.natCast_eq_natCast_iff] at h1
  have h2 : x.val % 2 ^ k = r := by
    have := h1; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hr]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  congr 1
  rw [← h2, Nat.mod_add_div]

end OMA.BinTransversal

open OMA.S_mse2060312_binary_transversal_sums in
theorem OMA.solution : type_of% @OMA.S_mse2060312_binary_transversal_sums.main := by
  intro k _ a b ha hb
  haveI : NeZero (2 ^ k) := ⟨by positivity⟩
  haveI : NeZero (2 ^ (k + 1)) := ⟨by positivity⟩
  have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (ZMod (2 ^ k)) := by simp [ZMod.card]
  let ea := Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).2 ⟨ha, hcard⟩)
  let eb := Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hb, hcard⟩)
  have hA : ∀ y, reduce k (a (ea.symm y)) = y := fun y => ea.apply_symm_apply y
  have hB : ∀ y, reduce k (b (eb.symm y)) = y := fun y => eb.apply_symm_apply y
  obtain ⟨π, hr, hi, hs, -⟩ := OMA.BinTransversal.key k
    (fun r => (a (ea.symm (r : ZMod (2 ^ k)))).val / 2 ^ k)
    (fun r => (b (eb.symm (r : ZMod (2 ^ k)))).val / 2 ^ k)
  have hval : ∀ i, ea.symm (((ea i).val : ℕ) : ZMod (2 ^ k)) = i := by
    intro i; rw [ZMod.natCast_zmod_val]; exact ea.symm_apply_apply i
  let τ : Fin (2 ^ k) → Fin (2 ^ k) := fun i => eb.symm ((π (ea i).val : ℕ) : ZMod (2 ^ k))
  have hτ : Function.Injective τ := by
    intro i j hij
    have h1 := eb.symm.injective hij
    rw [ZMod.natCast_eq_natCast_iff] at h1
    unfold Nat.ModEq at h1
    rw [Nat.mod_eq_of_lt (hr _ (ZMod.val_lt _)), Nat.mod_eq_of_lt (hr _ (ZMod.val_lt _))] at h1
    have h2 := hi _ (ZMod.val_lt _) _ (ZMod.val_lt _) h1
    exact ea.injective (ZMod.val_injective _ h2)
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ), ?_⟩
  have hsum : ∀ i, a i + b (τ i) =
      (((ea i).val + 2 ^ k * ((a (ea.symm (((ea i).val : ℕ) : ZMod (2 ^ k)))).val / 2 ^ k) +
        (π (ea i).val + 2 ^ k * ((b (eb.symm ((π (ea i).val : ℕ) : ZMod (2 ^ k)))).val / 2 ^ k))
        : ℕ) : ZMod (2 ^ (k + 1))) := by
    intro i
    rw [Nat.cast_add]
    congr 1
    · conv_lhs => rw [← hval i]
      exact OMA.BinTransversal.rep k _ (ZMod.val_lt _) _ (hA _)
    · exact OMA.BinTransversal.rep k _ (hr _ (ZMod.val_lt _)) _ (hB _)
  intro i j hij
  simp only [Equiv.ofBijective_apply] at hij
  rw [hsum i, hsum j, ZMod.natCast_eq_natCast_iff] at hij
  have h2 := hs (ea i).val (ZMod.val_lt _) (ea j).val (ZMod.val_lt _)
    (by rw [show 2 * 2 ^ k = 2 ^ (k + 1) by ring]; exact hij)
  exact ea.injective (ZMod.val_injective _ h2)
