import FormalConjectures.ErdosProblems.«787»

open Filter Finset Real

namespace OMA.E787

private lemma init_seg {α : Type*} [DecidableEq α] (s : Finset α) (sc : α → ℕ) (n : ℕ) (hn : n ≤ s.card) :
    ∃ t ⊆ s, t.card = n ∧ ∀ {x y}, x ∈ t → y ∈ s → sc y < sc x → y ∈ t := by
  suffices h : ∀ m (s : Finset α), s.card = m → n ≤ m →
      ∃ t ⊆ s, t.card = n ∧ ∀ {x y}, x ∈ t → y ∈ s → sc y < sc x → y ∈ t from h _ s rfl hn
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
    intro s hm hn
    rcases eq_or_lt_of_le hn with rfl | hlt
    · grind
    obtain ⟨w, hw, hmax⟩ := exists_max_image s sc (card_pos.1 (by omega))
    obtain ⟨t, ht, hc, hd⟩ := ih (m - 1) (by omega) (s.erase w) (by grind) (by omega)
    refine ⟨t, ht.trans (erase_subset _ _), hc, fun hx hy hxy => hd hx (mem_erase.2 ⟨?_, hy⟩) hxy⟩
    rintro rfl; exact (not_lt_of_ge (hmax _ (erase_subset _ _ (ht hx)))) hxy

private def dval {d : ℕ} (b : ℕ) (x : Fin d → ℕ) : ℕ := ∑ j, x j * b ^ j.1

private lemma dval_succ {d b : ℕ} (x : Fin (d + 1) → ℕ) :
    dval b x = x 0 + b * dval b (fun j => x j.succ) := by
  unfold dval; rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1; exact sum_congr rfl fun _ _ => by ring

private lemma dval_inj {d b : ℕ} (hb : 1 < b) {x y : Fin d → ℕ} (hx : ∀ j, x j < b) (hy : ∀ j, y j < b)
    (h : dval b x = dval b y) : x = y := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    rw [dval_succ, dval_succ] at h
    have h0 : x 0 = y 0 := by
      simpa [Nat.add_mod, Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hy 0), Nat.mul_mod_right] using
        congrArg (· % b) h
    rw [h0, Nat.add_right_inj] at h
    have ht := ih (fun j => hx j.succ) (fun j => hy j.succ) (Nat.eq_of_mul_eq_mul_left (by omega) h)
    funext j; exact Fin.cases h0 (congrFun ht) j

private abbrev Lay (d M R : ℕ) := Fin R × (Fin d → Fin M)
private def wt {d M R : ℕ} (p : Lay d M R) : ℕ := p.1.1 + 2 * ∑ j : Fin d, (p.2 j).1 ^ 2
private def row {d M R : ℕ} (p : Lay d M R) : Fin (d + 1) → ℕ := Fin.cons (2 ^ p.1.1) fun j => 2 ^ p.1.1 * (p.2 j).1
private def base (M R : ℕ) : ℕ := 2 ^ R * (M + 1) + 1
private def code {d M R : ℕ} (p : Lay d M R) : ℤ := dval (base M R) (row p)
private def cls {d M R : ℕ} (p : Lay d M R) : Fin R × (Fin d → Fin 2) := (p.1, fun j => ⟨(p.2 j).1 % 2, Nat.mod_lt _ (by decide)⟩)

private lemma code_inj {d M R : ℕ} : Function.Injective (@code d M R) := fun p q h => by
  have rbd (u : Lay d M R) (j : Fin (d + 1)) : row u j < base M R := by
    have hp : 2 ^ u.1.1 ≤ 2 ^ R := Nat.pow_le_pow_right (by decide) u.1.2.le
    refine Fin.cases (Nat.lt_succ_of_le (hp.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos M))))
      (fun j => Nat.lt_succ_of_le (Nat.mul_le_mul hp (by have := (u.2 j).2; omega))) j
  have hb : 1 < base M R := by
    have : 0 < 2 ^ R * (M + 1) := by positivity
    unfold base; omega
  have hrs := dval_inj hb (rbd p) (rbd q) (Int.ofNat.inj h)
  have h0 : (2 : ℕ) ^ p.1.1 = 2 ^ q.1.1 := congrFun hrs 0
  have he := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective h0
  refine Prod.ext (Fin.ext he) (funext fun j => Fin.ext ?_)
  have hs : 2 ^ p.1.1 * (p.2 j).1 = 2 ^ q.1.1 * (q.2 j).1 := congrFun hrs j.succ
  rw [← h0] at hs; exact Nat.eq_of_mul_eq_mul_left (by positivity) hs

private lemma same_cls {d M R : ℕ} {p q : Lay d M R} (hpq : p ≠ q) (hc : cls p = cls q)
    (hcap : max (wt p) (wt q) < R) : ∃ r : Lay d M R, wt r < max (wt p) (wt q) ∧ code r = code p + code q := by
  have hi : p.1 = q.1 := congrArg (fun c : Fin R × (Fin d → Fin 2) => c.1) hc
  let i := p.1.1; let x j := (p.2 j).1; let y j := (q.2 j).1; let z j := (x j + y j) / 2
  have hpar (j : Fin d) : x j % 2 = y j % 2 := congrArg (fun c : Fin R × (Fin d → Fin 2) => (c.2 j).1) hc
  have hz (j : Fin d) : 2 * z j = x j + y j := by grind
  have hzm (j : Fin d) : z j < M := by grind
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by by_contra! h; exact hpq (Prod.ext hi (funext fun j => Fin.ext (h j)))
  have hd : 4 ≤ ((x j : ℤ) - y j) ^ 2 := by
    have : 2 + x j ≤ y j ∨ 2 + y j ≤ x j := by grind
    rcases this with h | h <;> nlinarith
  have hsq : 4 ≤ ∑ l : Fin d, ((x l : ℤ) - y l) ^ 2 :=
    hd.trans (single_le_sum (fun l _ => sq_nonneg ((x l : ℤ) - y l)) (mem_univ j))
  have hid : 4 * (∑ l : Fin d, (z l : ℤ) ^ 2) + ∑ l : Fin d, ((x l : ℤ) - y l) ^ 2 =
      2 * (∑ l : Fin d, (x l : ℤ) ^ 2) + 2 * ∑ l : Fin d, (y l : ℤ) ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    have hc' : 2 * (z l : ℤ) = (x l : ℤ) + y l := by grind
    linear_combination (2 * (z l : ℤ) + x l + y l) * hc'
  have hs : 4 * (∑ l : Fin d, z l ^ 2) + 4 ≤ 2 * (∑ l : Fin d, x l ^ 2) + 2 * ∑ l : Fin d, y l ^ 2 := by
    exact_mod_cast (show 4 * (∑ l : Fin d, (z l : ℤ) ^ 2) + 4 ≤ 2 * (∑ l : Fin d, (x l : ℤ) ^ 2) + 2 * ∑ l : Fin d, (y l : ℤ) ^ 2 by omega)
  have hp : wt p = i + 2 * ∑ l : Fin d, x l ^ 2 := rfl
  have hq : wt q = i + 2 * ∑ l : Fin d, y l ^ 2 := by aesop
  have hiR : i + 1 < R := by omega
  let r : Lay d M R := (⟨i + 1, hiR⟩, fun l => ⟨z l, hzm l⟩)
  refine ⟨r, by change i + 1 + 2 * ∑ l : Fin d, z l ^ 2 < _; omega, ?_⟩
  have hrow (l : Fin (d + 1)) : row r l = row p l + row q l :=
    Fin.cases (by change (2 : ℕ) ^ (i + 1) = 2 ^ p.1.1 + 2 ^ q.1.1; rw [← hi, pow_succ]; dsimp [i]; omega)
      (fun l => by change (2 : ℕ) ^ (i + 1) * z l = 2 ^ p.1.1 * x l + 2 ^ q.1.1 * y l; rw [← hi, pow_succ, mul_assoc, hz, mul_add]) l
  unfold code dval; norm_cast; simp only [hrow, add_mul, sum_add_distrib]

private def maxAv (A : Finset ℤ) : ℕ := (A.powerset.filter fun S => Disjoint S.restrictedSumset A).sup card

private lemma ruzsa_fin {n d M : ℕ} (hn : n ≤ M ^ d) : ∃ A : Finset ℤ, A.card = n ∧ maxAv A ≤ (2 * d * M ^ 2 + 1) * 2 ^ d := by
  classical
  let R := 2 * d * M ^ 2 + 1
  let s := (univ : Finset (Lay d M R)).filter (wt · < R)
  let zl (x : Fin d → Fin M) : Lay d M R := (⟨0, by dsimp [R]; omega⟩, x)
  have hsn : n ≤ s.card := hn.trans <| by
    have hsub : univ.image zl ⊆ s := fun p hp => by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hp
      refine mem_filter.2 ⟨mem_univ _, Nat.lt_succ_of_le ?_⟩
      change 0 + 2 * ∑ j : Fin d, (x j).1 ^ 2 ≤ 2 * d * M ^ 2
      rw [zero_add, mul_assoc]
      exact Nat.mul_le_mul_left 2 ((sum_le_sum (g := fun _ => M ^ 2) fun j _ => Nat.pow_le_pow_left (x j).2.le 2).trans_eq (by simp))
    have hzinj : Function.Injective zl := fun _ _ h => congrArg Prod.snd h
    simpa [card_image_of_injective _ hzinj, Fintype.card_fun] using card_le_card hsub
  obtain ⟨t, ht, htn, hdown⟩ := init_seg s wt n hsn
  refine ⟨t.image code, (card_image_of_injective _ code_inj).trans htn, Finset.sup_le fun B hB => ?_⟩
  obtain ⟨hBA, hdis⟩ := mem_filter.1 hB
  let C := t.filter (code · ∈ B)
  have hC : C.image code = B := by grind
  have hcl : Set.InjOn cls (C : Set (Lay d M R)) := fun p hp q hq heq => by
    by_contra hne
    obtain ⟨hpt, hpB⟩ := mem_filter.1 (mem_coe.1 hp); obtain ⟨hqt, hqB⟩ := mem_filter.1 (mem_coe.1 hq)
    have hm := max_lt (mem_filter.1 (ht hpt)).2 (mem_filter.1 (ht hqt)).2
    obtain ⟨r, hw, hrs⟩ := same_cls hne heq hm
    have hrs' : r ∈ s := mem_filter.2 ⟨mem_univ _, hw.trans hm⟩
    have hrt : r ∈ t := by grind
    exact Finset.disjoint_left.1 hdis (hrs ▸ mem_image.2 ⟨(code p, code q), mem_offDiag.2 ⟨hpB, hqB, fun h => hne (code_inj h)⟩, rfl⟩)
      (mem_image.2 ⟨r, hrt, rfl⟩)
  rw [← hC, card_image_of_injective _ code_inj]
  simpa [Fintype.card_prod, Fintype.card_fun, R] using
    card_le_card_of_injOn cls (fun _ _ => mem_univ _) hcl

private lemma g_le {A : Finset ℤ} {n : ℕ} (hA : A.card = n) : Erdos787.g ℝ n ≤ maxAv A := by
  classical
  refine csSup_le ⟨0, fun D _ => ⟨∅, empty_subset D, by simp, by simp [Finset.restrictedSumset]⟩⟩ fun m hm => ?_
  let e : ℤ ↪ ℝ := ⟨fun x => (x : ℝ), Int.cast_injective⟩
  obtain ⟨B, hBs, hBc, hBd⟩ := hm (A.map e) (by simpa using hA)
  let D := A.filter (e · ∈ B)
  have hDm : D.map e = B := by grind
  have hDd : Disjoint D.restrictedSumset A := (Erdos787.disjoint_restrictedSumset_iff _ _).2 fun x hx y hy hxy hs =>
    (Erdos787.disjoint_restrictedSumset_iff _ _).1 hBd (e x) (mem_filter.1 hx).2 (e y) (mem_filter.1 hy).2
      (fun he => hxy (e.injective he)) (by aesop)
  exact (show m ≤ D.card by grind).trans (le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), hDd⟩))

end OMA.E787

open OMA.E787 in
theorem OMA.solution : type_of% @Erdos787.erdos_787.variants.choi := fun ε hε => by
  have hT : Tendsto (fun n : ℕ => √(log (n : ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ha : 0 < (2 / 5 : ℝ) + ε := by linarith
  filter_upwards [hT.eventually (eventually_ge_atTop (max 2 (10 / ((2 / 5 : ℝ) + ε)))), eventually_ge_atTop 2] with n ht hn
  let t := √(log (n : ℝ))
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := by linarith
  let d := ⌈t⌉₊; let M := ⌈exp t⌉₊
  have hd : t ≤ d := Nat.le_ceil _; have hd' : (d : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one ht0).le
  have hM : exp t ≤ M := Nat.le_ceil _; have hM0 : 0 < (M : ℝ) := (exp_pos _).trans_le hM
  have hM1 : 1 ≤ (M : ℝ) := (one_le_exp ht0).trans hM
  have hMlo : t ≤ log M := by rw [← log_exp t]; exact (log_le_log_iff (exp_pos _) hM0).2 hM
  have hn0 : 0 < (n : ℝ) := by positivity
  have htsq : t ^ 2 = log n := sq_sqrt (log_natCast_nonneg n)
  have hnM : n ≤ M ^ d := by
    exact_mod_cast (log_le_log_iff hn0 (pow_pos hM0 _)).1 (by rw [log_pow, ← htsq]; nlinarith)
  obtain ⟨A, hA, hbd⟩ := ruzsa_fin hnM
  have hlt : (Erdos787.g ℝ n : ℝ) < exp (10 * t) := by
    refine ((Nat.cast_le.2 (g_le hA)).trans (by exact_mod_cast hbd : (maxAv A : ℝ) ≤ (2 * d * (M : ℝ) ^ 2 + 1) * 2 ^ d)).trans_lt ?_
    have hlog2 : log (2 : ℝ) ≤ 1 := by rw [← log_exp 1]; exact (log_le_log_iff (by norm_num) (exp_pos _)).2 (by linarith [add_one_le_exp (1 : ℝ)])
    have hMhi : log (M : ℝ) ≤ t + 1 :=
      ((log_le_log_iff hM0 (show 0 < 2 * exp t by positivity)).2 (by linarith [(Nat.ceil_lt_add_one (exp_pos t).le).le, one_le_exp ht0])).trans
        (by rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]; linarith)
    have hLR : log (2 * (d : ℝ) * (M : ℝ) ^ 2 + 1) ≤ 2 * d + 2 * log M := by
      have h := (log_le_log_iff (by positivity) (by positivity)).2 (show 2 * (d : ℝ) * (M : ℝ) ^ 2 + 1 ≤ (2 * d + 1) * (M : ℝ) ^ 2 by nlinarith)
      rw [log_mul (by positivity) (by positivity), log_pow] at h
      have := log_le_sub_one_of_pos (show 0 < 2 * (d : ℝ) + 1 by positivity); grind
    refine (log_lt_log_iff (by positivity) (exp_pos _)).1 ?_
    rw [log_mul (by positivity) (by positivity), log_pow, log_exp]
    linarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg d)]
  have hle : exp (10 * t) ≤ (n : ℝ) ^ ((2 / 5 : ℝ) + ε) := by
    rw [rpow_def_of_pos hn0, exp_le_exp, ← htsq]
    have h1 : 10 ≤ ((2 / 5 : ℝ) + ε) * t := by have := (div_le_iff₀ ha).1 ((le_max_right _ _).trans ht); grind
    nlinarith
  linarith
