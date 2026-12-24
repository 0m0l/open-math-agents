import OMAStatements.S_universal_gluing_smooth_words

namespace OMA.R_universal_gluing_smooth_words_R1

open OMA.S_universal_gluing_smooth_words

/-- Odd return: every nonempty smooth word occurs twice in some smooth word at an odd offset. -/
def H1 : Prop :=
  ∀ p : List Nat, p ≠ [] → Smooth p →
    ∃ s : List Nat, Smooth s ∧ ∃ i j : Nat,
      i < j ∧ (j - i) % 2 = 1 ∧
      (s.drop i).take p.length = p ∧ (s.drop j).take p.length = p

/-- Factor closure: every contiguous factor of a smooth word is smooth. -/
def H2 : Prop :=
  ∀ a b c : List Nat, Smooth (a ++ b ++ c) → Smooth b

/-- One-step derivative lift: bridges of both length parities at least 2 between derivatives lift. -/
def H3 : Prop :=
  ∀ u v : List Nat, u ≠ [] → v ≠ [] → Smooth u → Smooth v →
    (∀ b : Nat, ∃ z : List Nat, 2 ≤ z.length ∧ z.length % 2 = b % 2 ∧
      Smooth (deriv u ++ z ++ deriv v)) →
    ∃ w : List Nat, Smooth (u ++ w ++ v)

lemma lengths_ne_nil : ∀ w : List Nat, w ≠ [] → lengths w ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [lengths]
  | a :: b :: rest, _ => by
      simp only [lengths]
      split <;> simp

lemma lengths_pos : ∀ (w : List Nat) (k : Nat), k ∈ lengths w → 1 ≤ k
  | [], _, hk => by simp [lengths] at hk
  | [_], k, hk => by
      simp [lengths] at hk
      omega
  | a :: b :: rest, k, hk => by
      simp only [lengths] at hk
      have hne : lengths (b :: rest) ≠ [] := lengths_ne_nil (b :: rest) (by simp)
      cases hlen : lengths (b :: rest) with
      | nil => exact absurd hlen hne
      | cons m ms =>
          rw [hlen] at hk
          split at hk
          · simp only [List.headD_cons, List.tail_cons, List.mem_cons] at hk
            rcases hk with rfl | hmem
            · omega
            · exact lengths_pos (b :: rest) k (by rw [hlen]; exact List.mem_cons_of_mem m hmem)
          · simp only [List.mem_cons] at hk
            rcases hk with rfl | hmem
            · omega
            · exact lengths_pos (b :: rest) k (by rw [hlen]; simp [hmem])

lemma lengths_sum : ∀ w : List Nat, (lengths w).sum = w.length
  | [] => by simp [lengths]
  | [_] => by simp [lengths]
  | a :: b :: rest => by
      have ih := lengths_sum (b :: rest)
      have hne : lengths (b :: rest) ≠ [] := lengths_ne_nil (b :: rest) (by simp)
      simp only [lengths]
      cases hlen : lengths (b :: rest) with
      | nil => exact absurd hlen hne
      | cons m ms =>
          rw [hlen] at ih
          split
          · simp only [List.headD_cons, List.tail_cons, List.sum_cons, List.length_cons] at ih ⊢
            omega
          · simp only [List.sum_cons, List.length_cons] at ih ⊢
            omega

lemma list_len_le_sum : ∀ l : List Nat, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum
  | [], _ => by simp
  | x :: xs, h => by
      have hx : 1 ≤ x := h x (List.mem_cons_self ..)
      have hxs : xs.length ≤ xs.sum :=
        list_len_le_sum xs (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.length_cons, List.sum_cons]
      omega

lemma trim_length_le (l : List Nat) : (trim l).length ≤ l.length := by
  unfold trim
  cases l with
  | nil => simp
  | cons x xs =>
      simp only [List.head?_cons]
      by_cases h : x = 1 <;> simp [h]

lemma deriv_length_lt (w : List Nat) (hw : w ≠ []) : (deriv w).length < w.length := by
  have hne : lengths w ≠ [] := lengths_ne_nil w hw
  have hsum : (lengths w).sum = w.length := lengths_sum w
  have hpos : ∀ x ∈ lengths w, 1 ≤ x := lengths_pos w
  cases hl : lengths w with
  | nil => exact absurd hl hne
  | cons k ks =>
      rw [hl] at hsum hpos
      have hk : 1 ≤ k := hpos k (List.mem_cons_self ..)
      have hks : ks.length ≤ ks.sum :=
        list_len_le_sum ks (fun y hy => hpos y (List.mem_cons_of_mem k hy))
      simp only [List.sum_cons] at hsum
      unfold deriv
      rw [hl]
      have hrev : (trim (trim (k :: ks)).reverse).reverse.length ≤ (trim (k :: ks)).length := by
        simpa using trim_length_le (trim (k :: ks)).reverse
      by_cases hk1 : k = 1
      · subst hk1
        have htrim : (trim (1 :: ks)).length = ks.length := by simp [trim]
        omega
      · have htrim : (trim (k :: ks)).length ≤ (k :: ks).length := trim_length_le (k :: ks)
        simp only [List.length_cons] at htrim
        omega

lemma level_deriv (w : List Nat) : ∀ n : Nat, level (deriv w) n = level w (n + 1)
  | 0 => rfl
  | n + 1 => congrArg deriv (level_deriv w n)

lemma smooth_deriv {w : List Nat} (hw : Smooth w) : Smooth (deriv w) := by
  intro n
  rw [level_deriv w n]
  exact hw (n + 1)

lemma level_nil : ∀ n : Nat, level [] n = []
  | 0 => rfl
  | n + 1 => by
      simp only [level]
      rw [level_nil n]
      rfl

lemma smooth_singleton_one : Smooth [1] := by
  intro n
  cases n with
  | zero =>
      simp [level, lengths]
  | succ m =>
      have h1 : deriv [1] = [] := by decide
      have hm : level [1] (m + 1) = [] := by
        rw [← level_deriv [1] m, h1, level_nil m]
      rw [hm]
      simp [lengths]

lemma take_drop_eq_mid (s : List Nat) (i len : Nat) :
    s = s.take i ++ (s.drop i).take len ++ s.drop (i + len) := by
  have h1 : s.take i ++ s.drop i = s := List.take_append_drop i s
  have h2 : (s.drop i).take len ++ (s.drop i).drop len = s.drop i :=
    List.take_append_drop len (s.drop i)
  have h3 : (s.drop i).drop len = s.drop (i + len) := by
    rw [List.drop_drop, Nat.add_comm]
  rw [h3] at h2
  rw [List.append_assoc, h2, h1]

lemma pump_odd (h1 : H1) (h2 : H2) {d z e : List Nat}
    (hne : d ++ z ++ e ≠ []) (hs : Smooth (d ++ z ++ e)) :
    ∃ z' : List Nat, z.length < z'.length ∧ z'.length % 2 ≠ z.length % 2 ∧
      Smooth (d ++ z' ++ e) := by
  let p := d ++ z ++ e
  have hp_pos : 1 ≤ p.length := by
    cases hp : p with
    | nil => exact absurd hp hne
    | cons _ _ => simp
  rcases h1 p hne hs with ⟨s, hss, i, j, hij, hodd, hi, hj⟩
  let δ := j - i
  have hδ1 : 1 ≤ δ := by omega
  have hδodd : δ % 2 = 1 := hodd
  have hij_eq : i + δ = j := by omega
  let t := (s.drop i).take (δ + p.length)
  have ht_smooth : Smooth t := by
    have hs_split : s = s.take i ++ t ++ s.drop (i + (δ + p.length)) :=
      take_drop_eq_mid s i (δ + p.length)
    exact h2 (s.take i) t (s.drop (i + (δ + p.length))) (hs_split ▸ hss)
  have hplen_le : p.length ≤ (s.drop j).length := by
    have hlen := congrArg List.length hj
    simp only [List.length_take] at hlen
    omega
  have hj_le : j + p.length ≤ s.length := by
    simp only [List.length_drop] at hplen_le
    omega
  have ht_len : t.length = δ + p.length := by
    simp only [t, List.length_take, List.length_drop]
    omega
  have ht_take_p : t.take p.length = p := by
    simp only [t, List.take_take]
    have hmin : min p.length (δ + p.length) = p.length := Nat.min_eq_left (by omega)
    rw [hmin]
    exact hi
  have ht_drop_δ : t.drop δ = p := by
    simp only [t, List.drop_take, List.drop_drop]
    rw [hij_eq]
    have hsub : δ + p.length - δ = p.length := by omega
    rw [hsub]
    exact hj
  have hp_len : p.length = d.length + z.length + e.length := by
    simp [p, List.length_append, Nat.add_assoc]
  have ht_take_d : t.take d.length = d := by
    have h1' : (t.take p.length).take d.length = t.take d.length := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [← h1', ht_take_p]
    simp [p, List.append_assoc]
  have ht_drop_dz : t.drop (d.length + (δ + z.length)) = e := by
    have hcomm : d.length + (δ + z.length) = δ + (d.length + z.length) := by omega
    rw [hcomm, ← List.drop_drop, ht_drop_δ]
    simp [p]
  let z' := (t.drop d.length).take (δ + z.length)
  have hz'_len : z'.length = δ + z.length := by
    simp only [z', List.length_take, List.length_drop, ht_len, hp_len]
    omega
  have ht_eq : d ++ z' ++ e = t := by
    have hmid := take_drop_eq_mid t d.length (δ + z.length)
    rw [ht_take_d, ht_drop_dz] at hmid
    exact hmid.symm
  refine ⟨z', by omega, by omega, ?_⟩
  rw [ht_eq]
  exact ht_smooth

lemma pump_any_parity (h1 : H1) (h2 : H2) {d z e : List Nat}
    (hs : Smooth (d ++ z ++ e)) :
    ∀ b : Nat, ∃ z' : List Nat, 2 ≤ z'.length ∧ z'.length % 2 = b % 2 ∧
      Smooth (d ++ z' ++ e) := by
  have hnonempty : ∃ z0 : List Nat, d ++ z0 ++ e ≠ [] ∧ Smooth (d ++ z0 ++ e) := by
    by_cases hne : d ++ z ++ e = []
    · simp [List.append_eq_nil_iff] at hne
      rcases hne with ⟨hd, _, he⟩
      subst hd; subst he
      exact ⟨[1], by simp, by simpa using smooth_singleton_one⟩
    · exact ⟨z, hne, hs⟩
  rcases hnonempty with ⟨z0, hne0, hs0⟩
  rcases pump_odd h1 h2 hne0 hs0 with ⟨z1, hlt1, _, hs1⟩
  have hne1 : d ++ z1 ++ e ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_append, List.length_nil] at hlen
    omega
  rcases pump_odd h1 h2 hne1 hs1 with ⟨z2, hlt2, _, hs2⟩
  have hz2_ge : 2 ≤ z2.length := by omega
  intro b
  by_cases hpar : z2.length % 2 = b % 2
  · exact ⟨z2, hz2_ge, hpar, hs2⟩
  · have hne2 : d ++ z2 ++ e ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_append, List.length_nil] at hlen
      omega
    rcases pump_odd h1 h2 hne2 hs2 with ⟨z3, hlt3, hflip, hs3⟩
    exact ⟨z3, by omega, by omega, hs3⟩

lemma glue_aux (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ N : Nat, ∀ u v : List Nat, u.length + v.length = N → Smooth u → Smooth v →
      ∃ w : List Nat, Smooth (u ++ w ++ v) := by
  intro N
  refine Nat.strongRecOn N ?_
  intro N ih u v hlen hsu hsv
  by_cases hu : u = []
  · subst hu
    exact ⟨[], by simpa using hsv⟩
  · by_cases hv : v = []
    · subst hv
      exact ⟨[], by simpa using hsu⟩
    · have hdu_lt : (deriv u).length < u.length := deriv_length_lt u hu
      have hdv_lt : (deriv v).length < v.length := deriv_length_lt v hv
      have hlt : (deriv u).length + (deriv v).length < N := by omega
      rcases ih ((deriv u).length + (deriv v).length) hlt (deriv u) (deriv v) rfl
          (smooth_deriv hsu) (smooth_deriv hsv) with ⟨z, hz⟩
      exact h3 u v hu hv hsu hsv (pump_any_parity h1 h2 hz)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_universal_gluing_smooth_words.main := by
  intro h1 h2 h3 u v hsu hsv
  exact glue_aux h1 h2 h3 (u.length + v.length) u v rfl hsu hsv

end OMA.R_universal_gluing_smooth_words_R1
