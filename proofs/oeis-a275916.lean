import OMAStatements.S_oeis_a275916

open OMA.S_oeis_a275916

namespace OMA.P_oeis_a275916

/-! ### Part 1: Tribonacci word and its prefix stability -/

def tau : Fin 3 → List (Fin 3)
  | 0 => [0, 1]
  | 1 => [0, 2]
  | 2 => [0]

def tauWord : ℕ → List (Fin 3)
  | 0 => [0]
  | k + 1 => (tauWord k).flatMap tau

lemma tau_nonempty (a : Fin 3) : 1 ≤ (tau a).length := by
  fin_cases a <;> simp [tau]

lemma tauWord_prefix_step (k : ℕ) : tauWord k <+: tauWord (k + 1) := by
  induction k with
  | zero => exact ⟨[1], rfl⟩
  | succ k ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨t.flatMap tau, ?_⟩
    change (tauWord k).flatMap tau ++ t.flatMap tau = (tauWord (k + 1)).flatMap tau
    rw [← List.flatMap_append, ht]

lemma tauWord_prefix_le {k m : ℕ} (h : k ≤ m) : tauWord k <+: tauWord m := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (tauWord_prefix_step _)

lemma tauWord_head_zero (k : ℕ) : ∃ t, tauWord k = 0 :: t := by
  have h : tauWord 0 <+: tauWord k := tauWord_prefix_le (Nat.zero_le k)
  rcases h with ⟨t, ht⟩
  exact ⟨t, by simpa [tauWord] using ht.symm⟩

lemma length_flatMap_ge {α β : Type*} (f : α → List β) (hf : ∀ a, 1 ≤ (f a).length)
    (l : List α) : l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := hf a
    omega

lemma tauWord_length_succ (k : ℕ) : (tauWord k).length + 1 ≤ (tauWord (k + 1)).length := by
  rcases tauWord_head_zero k with ⟨t, ht⟩
  have hlen : t.length ≤ (t.flatMap tau).length := length_flatMap_ge tau tau_nonempty t
  rw [tauWord, ht]
  simp only [List.flatMap_cons, tau, List.length_append, List.length_cons, List.length_nil]
  omega

lemma tauWord_length_ge (k : ℕ) : k + 1 ≤ (tauWord k).length := by
  induction k with
  | zero => simp [tauWord]
  | succ k ih =>
    have := tauWord_length_succ k
    omega

def trib (i : ℕ) : Fin 3 := (tauWord i).getD i 0

lemma getD_eq_of_prefix {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂)
    {i : ℕ} (hi : i < l₁.length) (d : α) : l₂.getD i d = l₁.getD i d := by
  rcases h with ⟨t, rfl⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma tauWord_getD_eq_trib {k i : ℕ} (hi : i < (tauWord k).length) :
    (tauWord k).getD i 0 = trib i := by
  unfold trib
  rcases le_total k i with hki | hik
  · exact (getD_eq_of_prefix (tauWord_prefix_le hki) hi 0).symm
  · exact getD_eq_of_prefix (tauWord_prefix_le hik) (by have := tauWord_length_ge i; omega) 0

lemma tauWord_getElem_eq_trib {k i : ℕ} (hi : i < (tauWord k).length) :
    (tauWord k)[i] = trib i := by
  have h := tauWord_getD_eq_trib hi
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h

/-! ### Part 2: Connecting yDiff and Y_rec to trib -/

def tribBlock : ℕ → List (Fin 3)
  | 3 => [0, 1, 0, 2]
  | 5 => [0, 1, 0, 1, 0, 2]
  | 6 => [0, 1, 0, 0, 1, 0, 2]
  | _ => []

def codeY : Fin 3 → ℕ
  | 0 => 3
  | 1 => 3
  | 2 => 2

lemma sigmaWord_mem (k : ℕ) : ∀ r ∈ sigmaWord k, r = 3 ∨ r = 5 ∨ r = 6 := by
  induction k with
  | zero =>
    intro r hr
    simp [sigmaWord] at hr
    exact Or.inl hr
  | succ k ih =>
    intro r hr
    simp only [sigmaWord, List.mem_flatMap] at hr
    rcases hr with ⟨x, hx, hrx⟩
    rcases ih x hx with rfl | rfl | rfl
    · simp [sigma] at hrx; omega
    · simp [sigma] at hrx; omega
    · simp [sigma] at hrx; omega

lemma tribBlock_map_codeY {r : ℕ} (hr : r = 3 ∨ r = 5 ∨ r = 6) :
    (tribBlock r).map codeY = diffBlock r := by
  rcases hr with rfl | rfl | rfl <;> rfl

lemma tribBlock_tau3 {r : ℕ} (hr : r = 3 ∨ r = 5 ∨ r = 6) :
    (((tribBlock r).flatMap tau).flatMap tau).flatMap tau = (sigma r).flatMap tribBlock := by
  rcases hr with rfl | rfl | rfl <;> rfl

lemma sigmaWord_flatMap_tribBlock (k : ℕ) :
    (sigmaWord k).flatMap tribBlock = tauWord (3 * k + 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : tauWord (3 * (k + 1) + 2) = (((tauWord (3 * k + 2)).flatMap tau).flatMap tau).flatMap tau := by
      have : 3 * (k + 1) + 2 = (3 * k + 2) + 3 := by omega
      rw [this]
      rfl
    rw [hstep, ← ih, sigmaWord]
    simp only [List.flatMap_assoc]
    refine List.flatMap_congr fun r hr => ?_
    simpa only [List.flatMap_assoc] using (tribBlock_tau3 (sigmaWord_mem k r hr)).symm

lemma yDiffsPrefix_eq (k : ℕ) :
    yDiffsPrefix k = (tauWord (3 * k + 2)).map codeY := by
  rw [yDiffsPrefix, ← sigmaWord_flatMap_tribBlock, List.map_flatMap]
  refine List.flatMap_congr fun r hr => ?_
  exact (tribBlock_map_codeY (sigmaWord_mem k r hr)).symm

lemma yDiff_eq_codeY (i : ℕ) : yDiff i = codeY (trib i) := by
  rw [yDiff, yDiffsPrefix_eq]
  have hlen : i < (tauWord (3 * i + 2)).length := by
    have := tauWord_length_ge (3 * i + 2)
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen]
  simp [tauWord_getElem_eq_trib hlen]

lemma Y_rec_step (n : ℕ) : Y_rec (n + 2) = Y_rec (n + 1) + codeY (trib n) := by
  rw [Y_rec, yDiff_eq_codeY]

lemma Y_rec_strictMono : StrictMono Y_rec := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  match n with
  | 0 => simp [Y_rec]
  | n + 1 =>
    rw [Y_rec_step]
    have h : 1 ≤ codeY (trib n) := by
      generalize trib n = a
      fin_cases a <;> simp [codeY]
    omega

lemma Y_rec_ge_double (n : ℕ) : 2 * n ≤ Y_rec n := by
  induction n with
  | zero => simp [Y_rec]
  | succ n ih =>
    match n with
    | 0 => simp [Y_rec]
    | n + 1 =>
      rw [Y_rec_step]
      have h : 2 ≤ codeY (trib n) := by
        generalize trib n = a
        fin_cases a <;> simp [codeY]
      omega

/-! ### Part 3: Expressing X_rec, D, S via trib and proving complementarity -/

def codeX : Fin 3 → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 1

def X_seq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => X_seq (n + 1) + codeX (trib n)

lemma X_seq_strictMono : StrictMono X_seq := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  match n with
  | 0 => simp [X_seq]
  | n + 1 =>
    rw [X_seq]
    have h : 1 ≤ codeX (trib n) := by
      generalize trib n = a
      fin_cases a <;> simp [codeX]
    omega

lemma X_seq_lt_Y_rec {n : ℕ} (hn : 1 ≤ n) : X_seq n < Y_rec n := by
  induction n with
  | zero => omega
  | succ n ih =>
    match n with
    | 0 => simp [X_seq, Y_rec]
    | n + 1 =>
      rw [X_seq, Y_rec_step]
      have h1 := ih (by omega)
      have h2 : codeX (trib n) ≤ codeY (trib n) := by
        generalize trib n = a
        fin_cases a <;> simp [codeX, codeY]
      omega

def L_idx : ℕ → ℕ
  | 0 => 0
  | n + 1 => L_idx n + (tau (trib n)).length

lemma tauWord_take_flatMap_length (n : ℕ) :
    ∀ k, n ≤ (tauWord k).length → (((tauWord k).take n).flatMap tau).length = L_idx n := by
  induction n with
  | zero =>
    intro k _
    simp [L_idx]
  | succ n ih =>
    intro k hk
    have hlt : n < (tauWord k).length := by omega
    rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.length_append,
      ih k (by omega), List.flatMap_cons, List.flatMap_nil, List.append_nil,
      tauWord_getElem_eq_trib hlt, L_idx]

lemma trib_at_L_idx (n j : ℕ) (hj : j < (tau (trib n)).length) :
    trib (L_idx n + j) = (tau (trib n)).getD j 0 := by
  let k := n + 1
  have hnk : n < (tauWord k).length := by
    have := tauWord_length_ge k; omega
  have htake : (tauWord k).take (n + 1) <+: tauWord k := List.take_prefix _ _
  have hpre : (((tauWord k).take (n + 1)).flatMap tau) <+: tauWord (k + 1) := by
    rcases htake with ⟨t, ht⟩
    refine ⟨t.flatMap tau, ?_⟩
    rw [show tauWord (k + 1) = (tauWord k).flatMap tau from rfl, ← List.flatMap_append, ht]
  have hsplit : ((tauWord k).take (n + 1)).flatMap tau =
      ((tauWord k).take n).flatMap tau ++ tau (trib n) := by
    rw [List.take_succ_eq_append_getElem hnk, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, tauWord_getElem_eq_trib hnk]
  have hL : (((tauWord k).take n).flatMap tau).length = L_idx n :=
    tauWord_take_flatMap_length n k (by omega)
  have hlt1 : L_idx n + j < (((tauWord k).take (n + 1)).flatMap tau).length := by
    rw [hsplit, List.length_append, hL]; omega
  have hlt2 : L_idx n + j < (tauWord (k + 1)).length :=
    lt_of_lt_of_le hlt1 hpre.length_le
  rw [← tauWord_getElem_eq_trib hlt2]
  have hget := getD_eq_of_prefix hpre hlt1 0
  have h1 : (tauWord (k + 1))[L_idx n + j] = (((tauWord k).take (n + 1)).flatMap tau)[L_idx n + j] := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2,
      List.getElem?_eq_getElem hlt1] using hget
  rw [h1]
  simp only [hsplit]
  have hge : (((tauWord k).take n).flatMap tau).length ≤ L_idx n + j := by omega
  rw [List.getElem_append_right hge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  simp only [Option.getD_some]
  congr 1
  omega

lemma X_seq_at_L_idx (n : ℕ) : X_seq (L_idx n + 1) + 1 = Y_rec (n + 1) := by
  induction n with
  | zero => simp [L_idx, X_seq, Y_rec]
  | succ n ih =>
    rw [L_idx, Y_rec_step]
    have h0 := trib_at_L_idx n 0 (by have := tau_nonempty (trib n); omega)
    generalize htn : trib n = a
    rw [htn] at h0
    fin_cases a
    · have h1 := trib_at_L_idx n 1 (by rw [htn]; simp [tau])
      rw [htn] at h1
      simp only [tau, List.length_cons, List.length_nil, codeY, List.getD_cons_zero,
        List.getD_cons_succ, add_zero] at h0 h1 ⊢
      have hx1 : X_seq (L_idx n + 2) = X_seq (L_idx n + 1) + codeX (trib (L_idx n)) := rfl
      have hx2 : X_seq (L_idx n + 3) = X_seq (L_idx n + 2) + codeX (trib (L_idx n + 1)) := rfl
      rw [show L_idx n + 2 + 1 = L_idx n + 3 by omega, hx2, hx1, h0, h1]
      simp only [codeX]
      omega
    · have h1 := trib_at_L_idx n 1 (by rw [htn]; simp [tau])
      rw [htn] at h1
      simp only [tau, List.length_cons, List.length_nil, codeY, List.getD_cons_zero,
        List.getD_cons_succ, add_zero] at h0 h1 ⊢
      have hx1 : X_seq (L_idx n + 2) = X_seq (L_idx n + 1) + codeX (trib (L_idx n)) := rfl
      have hx2 : X_seq (L_idx n + 3) = X_seq (L_idx n + 2) + codeX (trib (L_idx n + 1)) := rfl
      rw [show L_idx n + 2 + 1 = L_idx n + 3 by omega, hx2, hx1, h0, h1]
      simp only [codeX]
      omega
    · simp only [tau, List.length_cons, List.length_nil, codeY, List.getD_cons_zero,
        add_zero] at h0 ⊢
      have hx1 : X_seq (L_idx n + 2) = X_seq (L_idx n + 1) + codeX (trib (L_idx n)) := rfl
      rw [show L_idx n + 1 + 1 = L_idx n + 2 by omega, hx1, h0]
      simp only [codeX]
      omega

lemma X_seq_at_L_idx_succ (n : ℕ) : X_seq (L_idx n + 2) = Y_rec (n + 1) + 1 := by
  have h0 := trib_at_L_idx n 0 (by have := tau_nonempty (trib n); omega)
  have hfirst : (tau (trib n)).getD 0 0 = 0 := by
    generalize trib n = a
    fin_cases a <;> rfl
  rw [hfirst, add_zero] at h0
  have hx : X_seq (L_idx n + 2) = X_seq (L_idx n + 1) + codeX (trib (L_idx n)) := rfl
  rw [hx, h0, codeX]
  have := X_seq_at_L_idx n
  omega

lemma X_Y_disjoint {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : X_seq i ≠ Y_rec j := by
  rcases Nat.exists_eq_add_of_le' hj with ⟨n, rfl⟩
  intro heq
  have h1 := X_seq_at_L_idx n
  have h2 := X_seq_at_L_idx_succ n
  rcases le_or_gt i (L_idx n + 1) with hle | hgt
  · have := X_seq_strictMono.monotone hle
    omega
  · have := X_seq_strictMono.monotone (show L_idx n + 2 ≤ i by omega)
    omega

lemma X_Y_cover (m : ℕ) (hm : 1 ≤ m) :
    (∃ k, 1 ≤ k ∧ Y_rec k = m) ∨ (∃ k, 1 ≤ k ∧ X_seq k = m) := by
  by_cases h1 : m = 1
  · exact Or.inr ⟨1, le_rfl, by simp [X_seq, h1]⟩
  · have hex : ∃ n, m < Y_rec (n + 1) := ⟨m, by have := Y_rec_ge_double (m + 1); omega⟩
    let r := Nat.find hex
    have hr : m < Y_rec (r + 1) := Nat.find_spec hex
    match hreq : r with
    | 0 =>
      simp [Y_rec] at hr
      omega
    | n + 1 =>
      change m < Y_rec (n + 2) at hr
      have hle : Y_rec (n + 1) ≤ m := by
        have hmin := Nat.find_min hex (show n < r by omega)
        omega
      by_cases heq : Y_rec (n + 1) = m
      · exact Or.inl ⟨n + 1, by omega, heq⟩
      · have hgt : Y_rec (n + 1) < m := by omega
        have hstep : Y_rec (n + 2) = Y_rec (n + 1) + codeY (trib n) := Y_rec_step n
        have h2 := X_seq_at_L_idx_succ n
        have h3 : X_seq (L_idx (n + 1) + 1) + 1 = Y_rec (n + 2) := X_seq_at_L_idx (n + 1)
        by_cases hm1 : m = Y_rec (n + 1) + 1
        · exact Or.inr ⟨L_idx n + 2, by omega, by omega⟩
        · have hbound : codeY (trib n) ≤ 3 := by
            generalize trib n = a
            fin_cases a <;> simp [codeY]
          exact Or.inr ⟨L_idx (n + 1) + 1, by omega, by omega⟩

lemma nth_eq_of_strictMono {p : ℕ → Prop} {f : ℕ → ℕ}
    (hf : StrictMono f) (hp : ∀ m, p m ↔ ∃ n, f n = m) :
    ∀ n, Nat.nth p n = f n := by
  have hinf : (Set.ofPred p).Infinite := by
    have hsub : Set.range f ⊆ Set.ofPred p := by
      rintro m ⟨n, rfl⟩
      exact (hp _).2 ⟨n, rfl⟩
    exact (Set.infinite_range_of_injective hf.injective).mono hsub
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hmem : p (Nat.nth p n) := Nat.nth_mem_of_infinite hinf n
    rcases (hp _).1 hmem with ⟨k, hk⟩
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · have h1 := Nat.nth_strictMono hinf hlt
      rw [ih k hlt] at h1
      omega
    · exact hk.symm
    · have hpfn : p (f n) := (hp _).2 ⟨n, rfl⟩
      have hmem2 : f n ∈ Set.range (Nat.nth p) := by
        rw [Nat.range_nth_of_infinite hinf]; exact hpfn
      rcases hmem2 with ⟨j, hj⟩
      rcases lt_or_ge j n with hjlt | hjge
      · rw [ih j hjlt] at hj
        exact absurd (hf.injective hj) (by omega)
      · have hle : Nat.nth p n ≤ Nat.nth p j := (Nat.nth_strictMono hinf).monotone hjge
        rw [hj, ← hk] at hle
        exact absurd (hf hgt) (by omega)

lemma X_rec_eq_X_seq (n : ℕ) : X_rec n = X_seq n := by
  match n with
  | 0 => rfl
  | n + 1 =>
    rw [X_rec]
    have h := nth_eq_of_strictMono (f := fun k => X_seq (k + 1))
      (fun a b hab => X_seq_strictMono (by omega))
      (p := fun m => 0 < m ∧ ∀ k, 1 ≤ k → Y_rec k ≠ m)
      (by
        intro m
        constructor
        · rintro ⟨hm, hno⟩
          rcases X_Y_cover m hm with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
          · exact absurd rfl (hno k hk)
          · exact ⟨k - 1, by congr 1; omega⟩
        · rintro ⟨k, rfl⟩
          refine ⟨by have := X_seq_strictMono (show 0 < k + 1 by omega); simp [X_seq] at this; omega, ?_⟩
          intro j hj hEq
          exact X_Y_disjoint (by omega) hj hEq.symm)
      n
    exact h

/-! ### Part 4: Complementarity of D = Y_rec - X_seq and S = Y_rec + X_seq -/

def D_seq (n : ℕ) : ℕ := Y_rec n - X_seq n
def S_seq (n : ℕ) : ℕ := Y_rec n + X_seq n

def codeD : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1

def codeS : Fin 3 → ℕ
  | 0 => 5
  | 1 => 4
  | 2 => 3

lemma D_seq_step (n : ℕ) : D_seq (n + 2) = D_seq (n + 1) + codeD (trib n) := by
  unfold D_seq
  rw [Y_rec_step, X_seq]
  have hlt := X_seq_lt_Y_rec (show 1 ≤ n + 1 by omega)
  have hcode : codeX (trib n) + codeD (trib n) = codeY (trib n) := by
    generalize trib n = a
    fin_cases a <;> rfl
  omega

lemma S_seq_step (n : ℕ) : S_seq (n + 2) = S_seq (n + 1) + codeS (trib n) := by
  unfold S_seq
  rw [Y_rec_step, X_seq]
  have hcode : codeY (trib n) + codeX (trib n) = codeS (trib n) := by
    generalize trib n = a
    fin_cases a <;> rfl
  omega

lemma D_seq_strictMono : StrictMono D_seq := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  match n with
  | 0 => simp [D_seq, Y_rec, X_seq]
  | n + 1 =>
    rw [D_seq_step]
    have h : 1 ≤ codeD (trib n) := by
      generalize trib n = a
      fin_cases a <;> simp [codeD]
    omega

lemma S_seq_strictMono : StrictMono S_seq := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  match n with
  | 0 => simp [S_seq, Y_rec, X_seq]
  | n + 1 =>
    rw [S_seq_step]
    have h : 1 ≤ codeS (trib n) := by
      generalize trib n = a
      fin_cases a <;> simp [codeS]
    omega

lemma S_seq_ge_triple (n : ℕ) : 3 * n ≤ S_seq n := by
  induction n with
  | zero => simp [S_seq, Y_rec, X_seq]
  | succ n ih =>
    match n with
    | 0 => simp [S_seq, Y_rec, X_seq]
    | n + 1 =>
      rw [S_seq_step]
      have h : 3 ≤ codeS (trib n) := by
        generalize trib n = a
        fin_cases a <;> simp [codeS]
      omega

def tau2 (a : Fin 3) : List (Fin 3) := (tau a).flatMap tau

lemma tau2_length_ge (a : Fin 3) : 2 ≤ (tau2 a).length := by
  fin_cases a <;> simp [tau2, tau]

def M_idx : ℕ → ℕ
  | 0 => 0
  | n + 1 => M_idx n + (tau2 (trib n)).length

lemma tauWord_take_flatMap_tau2_length (n : ℕ) :
    ∀ k, n ≤ (tauWord k).length → (((tauWord k).take n).flatMap tau2).length = M_idx n := by
  induction n with
  | zero =>
    intro k _
    simp [M_idx]
  | succ n ih =>
    intro k hk
    have hlt : n < (tauWord k).length := by omega
    rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.length_append,
      ih k (by omega), List.flatMap_cons, List.flatMap_nil, List.append_nil,
      tauWord_getElem_eq_trib hlt, M_idx]

lemma trib_at_M_idx (n j : ℕ) (hj : j < (tau2 (trib n)).length) :
    trib (M_idx n + j) = (tau2 (trib n)).getD j 0 := by
  let k := n + 1
  have hnk : n < (tauWord k).length := by
    have := tauWord_length_ge k; omega
  have htake : (tauWord k).take (n + 1) <+: tauWord k := List.take_prefix _ _
  have hpre : (((tauWord k).take (n + 1)).flatMap tau2) <+: tauWord (k + 2) := by
    rcases htake with ⟨t, ht⟩
    refine ⟨t.flatMap tau2, ?_⟩
    have htw : tauWord (k + 2) = (tauWord k).flatMap tau2 := by
      show ((tauWord k).flatMap tau).flatMap tau = (tauWord k).flatMap tau2
      rw [List.flatMap_assoc]
      rfl
    rw [htw, ← List.flatMap_append, ht]
  have hsplit : ((tauWord k).take (n + 1)).flatMap tau2 =
      ((tauWord k).take n).flatMap tau2 ++ tau2 (trib n) := by
    rw [List.take_succ_eq_append_getElem hnk, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, tauWord_getElem_eq_trib hnk]
  have hM : (((tauWord k).take n).flatMap tau2).length = M_idx n :=
    tauWord_take_flatMap_tau2_length n k (by omega)
  have hlt1 : M_idx n + j < (((tauWord k).take (n + 1)).flatMap tau2).length := by
    rw [hsplit, List.length_append, hM]; omega
  have hlt2 : M_idx n + j < (tauWord (k + 2)).length :=
    lt_of_lt_of_le hlt1 hpre.length_le
  rw [← tauWord_getElem_eq_trib hlt2]
  have hget := getD_eq_of_prefix hpre hlt1 0
  have h1 : (tauWord (k + 2))[M_idx n + j] = (((tauWord k).take (n + 1)).flatMap tau2)[M_idx n + j] := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2,
      List.getElem?_eq_getElem hlt1] using hget
  rw [h1]
  simp only [hsplit]
  have hge : (((tauWord k).take n).flatMap tau2).length ≤ M_idx n + j := by omega
  rw [List.getElem_append_right hge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  simp only [Option.getD_some]
  congr 1
  omega

lemma trib_M_idx_0 (n : ℕ) : trib (M_idx n) = 0 := by
  have h := trib_at_M_idx n 0 (by have := tau2_length_ge (trib n); omega)
  have h0 : (tau2 (trib n)).getD 0 0 = 0 := by
    generalize trib n = a
    fin_cases a <;> rfl
  rw [h0, add_zero] at h
  exact h

lemma trib_M_idx_1 (n : ℕ) : trib (M_idx n + 1) = 1 := by
  have h := trib_at_M_idx n 1 (by have := tau2_length_ge (trib n); omega)
  have h1 : (tau2 (trib n)).getD 1 0 = 1 := by
    generalize trib n = a
    fin_cases a <;> rfl
  rw [h1] at h
  exact h

lemma D_seq_at_M_idx (n : ℕ) : D_seq (M_idx n + 2) + 1 = S_seq (n + 1) := by
  induction n with
  | zero =>
    have h0 : trib 0 = 0 := by
      have := trib_M_idx_0 0
      simpa [M_idx] using this
    rw [M_idx, zero_add, D_seq_step 0, h0]
    simp [D_seq, S_seq, Y_rec, X_seq, codeD]
  | succ n ih =>
    rw [M_idx, S_seq_step]
    have h1 := trib_M_idx_1 n
    have hnext := trib_M_idx_0 (n + 1)
    rw [M_idx] at hnext
    generalize htn : trib n = a
    rw [htn] at hnext
    fin_cases a
    · have h2 := trib_at_M_idx n 2 (by rw [htn]; simp [tau2, tau])
      have h3 := trib_at_M_idx n 3 (by rw [htn]; simp [tau2, tau])
      rw [htn] at h2 h3
      simp only [tau2, tau, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, List.length_cons, List.length_nil, codeS,
        List.getD_cons_zero, List.getD_cons_succ] at h2 h3 hnext ⊢
      have hd1 := D_seq_step (M_idx n + 1)
      have hd2 := D_seq_step (M_idx n + 2)
      have hd3 := D_seq_step (M_idx n + 3)
      have hd4 := D_seq_step (M_idx n + 4)
      rw [h1] at hd1; rw [h2] at hd2; rw [h3] at hd3; rw [hnext] at hd4
      simp only [codeD] at hd1 hd2 hd3 hd4
      norm_num [add_assoc] at hd1 hd2 hd3 hd4 ⊢
      omega
    · have h2 := trib_at_M_idx n 2 (by rw [htn]; simp [tau2, tau])
      rw [htn] at h2
      simp only [tau2, tau, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, List.length_cons, List.length_nil, codeS,
        List.getD_cons_zero, List.getD_cons_succ] at h2 hnext ⊢
      have hd1 := D_seq_step (M_idx n + 1)
      have hd2 := D_seq_step (M_idx n + 2)
      have hd3 := D_seq_step (M_idx n + 3)
      rw [h1] at hd1; rw [h2] at hd2; rw [hnext] at hd3
      simp only [codeD] at hd1 hd2 hd3
      norm_num [add_assoc] at hd1 hd2 hd3 ⊢
      omega
    · simp only [tau2, tau, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, List.length_cons, List.length_nil, codeS] at hnext ⊢
      have hd1 := D_seq_step (M_idx n + 1)
      have hd2 := D_seq_step (M_idx n + 2)
      rw [h1] at hd1; rw [hnext] at hd2
      simp only [codeD] at hd1 hd2
      norm_num [add_assoc] at hd1 hd2 ⊢
      omega

lemma D_seq_at_M_idx_succ (n : ℕ) : D_seq (M_idx n + 3) = S_seq (n + 1) + 1 := by
  have hd := D_seq_step (M_idx n + 1)
  rw [trib_M_idx_1 n, codeD] at hd
  norm_num [add_assoc] at hd
  have := D_seq_at_M_idx n
  omega

lemma D_S_disjoint {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : D_seq i ≠ S_seq j := by
  rcases Nat.exists_eq_add_of_le' hj with ⟨n, rfl⟩
  intro heq
  have h1 := D_seq_at_M_idx n
  have h2 := D_seq_at_M_idx_succ n
  rcases le_or_gt i (M_idx n + 2) with hle | hgt
  · have := D_seq_strictMono.monotone hle
    omega
  · have := D_seq_strictMono.monotone (show M_idx n + 3 ≤ i by omega)
    omega

lemma D_S_cover (m : ℕ) (hm : 1 ≤ m) :
    (∃ k, 1 ≤ k ∧ S_seq k = m) ∨ (∃ k, 1 ≤ k ∧ D_seq k = m) := by
  by_cases h1 : m = 1
  · exact Or.inr ⟨1, le_rfl, by simp [D_seq, Y_rec, X_seq, h1]⟩
  by_cases h2 : m = 2
  · have h0 : trib 0 = 0 := by have := trib_M_idx_0 0; simpa [M_idx] using this
    exact Or.inr ⟨2, by omega, by rw [D_seq_step 0, h0]; simp [D_seq, Y_rec, X_seq, codeD, h2]⟩
  · have hex : ∃ n, m < S_seq (n + 1) := ⟨m, by have := S_seq_ge_triple (m + 1); omega⟩
    let r := Nat.find hex
    have hr : m < S_seq (r + 1) := Nat.find_spec hex
    match hreq : r with
    | 0 =>
      simp [S_seq, Y_rec, X_seq] at hr
      omega
    | n + 1 =>
      change m < S_seq (n + 2) at hr
      have hle : S_seq (n + 1) ≤ m := by
        have hmin := Nat.find_min hex (show n < r by omega)
        omega
      by_cases heq : S_seq (n + 1) = m
      · exact Or.inl ⟨n + 1, by omega, heq⟩
      · have hgt : S_seq (n + 1) < m := by omega
        have hstep : S_seq (n + 2) = S_seq (n + 1) + codeS (trib n) := S_seq_step n
        have ha := D_seq_at_M_idx_succ n
        have hb := D_seq_at_M_idx (n + 1)
        let d := m - (S_seq (n + 1) + 1)
        have hd_bound : d < codeS (trib n) - 1 := by omega
        have hval : D_seq (M_idx n + 3 + d) = S_seq (n + 1) + 1 + d := by
          generalize htn : trib n = a
          rw [htn] at hd_bound
          fin_cases a
          · simp only [codeS] at hd_bound
            have h2 := trib_at_M_idx n 2 (by rw [htn]; simp [tau2, tau])
            have h3 := trib_at_M_idx n 3 (by rw [htn]; simp [tau2, tau])
            have hnext := trib_M_idx_0 (n + 1)
            rw [M_idx, htn] at hnext
            rw [htn] at h2 h3
            simp only [tau2, tau, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.cons_append, List.nil_append, List.length_cons, List.length_nil,
              List.getD_cons_zero, List.getD_cons_succ] at h2 h3 hnext
            have hd2 := D_seq_step (M_idx n + 2)
            have hd3 := D_seq_step (M_idx n + 3)
            have hd4 := D_seq_step (M_idx n + 4)
            rw [h2] at hd2; rw [h3] at hd3; rw [hnext] at hd4
            simp only [codeD] at hd2 hd3 hd4
            norm_num [add_assoc] at hd2 hd3 hd4
            interval_cases d <;> norm_num [add_assoc] <;> omega
          · simp only [codeS] at hd_bound
            have h2 := trib_at_M_idx n 2 (by rw [htn]; simp [tau2, tau])
            have hnext := trib_M_idx_0 (n + 1)
            rw [M_idx, htn] at hnext
            rw [htn] at h2
            simp only [tau2, tau, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.cons_append, List.nil_append, List.length_cons, List.length_nil,
              List.getD_cons_zero, List.getD_cons_succ] at h2 hnext
            have hd2 := D_seq_step (M_idx n + 2)
            have hd3 := D_seq_step (M_idx n + 3)
            rw [h2] at hd2; rw [hnext] at hd3
            simp only [codeD] at hd2 hd3
            norm_num [add_assoc] at hd2 hd3
            interval_cases d <;> norm_num [add_assoc] <;> omega
          · simp only [codeS] at hd_bound
            have hnext := trib_M_idx_0 (n + 1)
            rw [M_idx, htn] at hnext
            simp only [tau2, tau, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hnext
            have hd2 := D_seq_step (M_idx n + 2)
            rw [hnext] at hd2
            simp only [codeD] at hd2
            norm_num [add_assoc] at hd2
            interval_cases d <;> norm_num [add_assoc] <;> omega
        exact Or.inr ⟨M_idx n + 3 + d, by omega, by omega⟩

/-! ### Part 5: Exact closed-form spiral coordinates -/

lemma sqrt_eq_of_bounds {n k : ℕ} (h1 : k * k ≤ n) (h2 : n < (k + 1) * (k + 1)) :
    Nat.sqrt n = k := by
  have hle : k ≤ Nat.sqrt n := Nat.le_sqrt.2 h1
  have hlt : Nat.sqrt n < k + 1 := Nat.sqrt_lt.2 h2
  omega

lemma sq_two_mul_sub_one {r : ℕ} (hr : 1 ≤ r) :
    (2 * r - 1) ^ 2 = 4 * r ^ 2 - 4 * r + 1 := by
  have h1 : 1 ≤ 2 * r := by omega
  have h2 : 4 * r ≤ 4 * r ^ 2 := by nlinarith
  zify [h1, h2]
  ring

lemma sq_two_mul_sub_one_add {r : ℕ} (hr : 1 ≤ r) :
    (2 * r - 1) ^ 2 + (2 * r - 1) = 4 * r ^ 2 - 2 * r := by
  have hsq := sq_two_mul_sub_one hr
  have h2 : 4 * r ≤ 4 * r ^ 2 := by nlinarith
  omega

lemma spiralStep_right {r j : ℕ} (hr : 1 ≤ r) (hj : j < 2 * r - 1) :
    spiralStep ((2 * r - 1) ^ 2 + j) = (0, 1) := by
  unfold spiralStep
  have hsq : Nat.sqrt (4 * ((2 * r - 1) ^ 2 + j) + 1) = 4 * r - 2 := by
    apply sqrt_eq_of_bounds
    · zify [(show 2 ≤ 4 * r by omega), (show 1 ≤ 2 * r by omega)]; nlinarith
    · zify [(show 2 ≤ 4 * r by omega), (show 1 ≤ 2 * r by omega)] at hj ⊢; nlinarith
  rw [hsq]
  have hmod : (4 * r - 2) % 4 = 2 := by omega
  rw [hmod]
  rfl

lemma spiralStep_top {r j : ℕ} (hr : 1 ≤ r) (hj : j < 2 * r) :
    spiralStep (4 * r ^ 2 - 2 * r + j) = (-1, 0) := by
  unfold spiralStep
  have hsq : Nat.sqrt (4 * (4 * r ^ 2 - 2 * r + j) + 1) = 4 * r - 1 := by
    have h2 : 2 * r ≤ 4 * r ^ 2 := by nlinarith
    apply sqrt_eq_of_bounds
    · zify [(show 1 ≤ 4 * r by omega), h2]; nlinarith
    · zify [(show 1 ≤ 4 * r by omega), h2]; nlinarith
  rw [hsq]
  have hmod : (4 * r - 1) % 4 = 3 := by omega
  rw [hmod]
  rfl

lemma spiralStep_left {r j : ℕ} (hr : 1 ≤ r) (hj : j < 2 * r) :
    spiralStep (4 * r ^ 2 + j) = (0, -1) := by
  unfold spiralStep
  have hsq : Nat.sqrt (4 * (4 * r ^ 2 + j) + 1) = 4 * r := by
    apply sqrt_eq_of_bounds <;> nlinarith
  rw [hsq]
  have hmod : (4 * r) % 4 = 0 := by omega
  rw [hmod]
  rfl

lemma spiralStep_bottom {r j : ℕ} (hr : 1 ≤ r) (hj : j ≤ 2 * r) :
    spiralStep (4 * r ^ 2 + 2 * r + j) = (1, 0) := by
  unfold spiralStep
  have hsq : Nat.sqrt (4 * (4 * r ^ 2 + 2 * r + j) + 1) = 4 * r + 1 := by
    apply sqrt_eq_of_bounds <;> nlinarith
  rw [hsq]
  have hmod : (4 * r + 1) % 4 = 1 := by omega
  rw [hmod]
  rfl

lemma spiral_shell_start (r : ℕ) (hr : 1 ≤ r) :
    spiral ((2 * r - 1) ^ 2) = ((r : ℤ), -(r - 1 : ℤ)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    match r with
    | 0 =>
      rfl
    | r + 1 =>
      have hr1 : 1 ≤ r + 1 := by omega
      have hstart := ih hr1
      have hright : ∀ j ≤ 2 * (r + 1) - 1,
          spiral ((2 * (r + 1) - 1) ^ 2 + j) = (((r + 1 : ℕ) : ℤ), -(r : ℤ) + j) := by
        intro j hj
        induction j with
        | zero =>
          simpa using hstart
        | succ j ihj =>
          rw [show (2 * (r + 1) - 1) ^ 2 + (j + 1) = ((2 * (r + 1) - 1) ^ 2 + j) + 1 by omega,
            spiral, ihj (by omega), spiralStep_right hr1 (by omega)]
          ext <;> simp <;> ring
      have htop_start : spiral (4 * (r + 1) ^ 2 - 2 * (r + 1)) = (((r + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ)) := by
        have h := hright (2 * (r + 1) - 1) le_rfl
        have hidx : (2 * (r + 1) - 1) ^ 2 + (2 * (r + 1) - 1) = 4 * (r + 1) ^ 2 - 2 * (r + 1) :=
          sq_two_mul_sub_one_add hr1
        rw [hidx] at h
        rw [h]
        ext <;> simp <;> omega
      have htop : ∀ j ≤ 2 * (r + 1),
          spiral (4 * (r + 1) ^ 2 - 2 * (r + 1) + j) = (((r + 1 : ℕ) : ℤ) - j, ((r + 1 : ℕ) : ℤ)) := by
        intro j hj
        induction j with
        | zero => simpa using htop_start
        | succ j ihj =>
          rw [show 4 * (r + 1) ^ 2 - 2 * (r + 1) + (j + 1) = (4 * (r + 1) ^ 2 - 2 * (r + 1) + j) + 1 by omega,
            spiral, ihj (by omega), spiralStep_top hr1 (by omega)]
          ext <;> simp <;> ring
      have hleft_start : spiral (4 * (r + 1) ^ 2) = (-((r + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ)) := by
        have h := htop (2 * (r + 1)) le_rfl
        have hidx : 4 * (r + 1) ^ 2 - 2 * (r + 1) + 2 * (r + 1) = 4 * (r + 1) ^ 2 := by
          have : 2 * (r + 1) ≤ 4 * (r + 1) ^ 2 := by nlinarith
          omega
        rw [hidx] at h
        rw [h]
        ext <;> simp <;> ring
      have hleft : ∀ j ≤ 2 * (r + 1),
          spiral (4 * (r + 1) ^ 2 + j) = (-((r + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ) - j) := by
        intro j hj
        induction j with
        | zero => simpa using hleft_start
        | succ j ihj =>
          rw [show 4 * (r + 1) ^ 2 + (j + 1) = (4 * (r + 1) ^ 2 + j) + 1 by omega,
            spiral, ihj (by omega), spiralStep_left hr1 (by omega)]
          ext <;> simp <;> ring
      have hbot_start : spiral (4 * (r + 1) ^ 2 + 2 * (r + 1)) = (-((r + 1 : ℕ) : ℤ), -((r + 1 : ℕ) : ℤ)) := by
        have h := hleft (2 * (r + 1)) le_rfl
        rw [h]
        ext <;> simp <;> ring
      have hbot : ∀ j ≤ 2 * (r + 1) + 1,
          spiral (4 * (r + 1) ^ 2 + 2 * (r + 1) + j) = (-((r + 1 : ℕ) : ℤ) + j, -((r + 1 : ℕ) : ℤ)) := by
        intro j hj
        induction j with
        | zero => simpa using hbot_start
        | succ j ihj =>
          rw [show 4 * (r + 1) ^ 2 + 2 * (r + 1) + (j + 1) = (4 * (r + 1) ^ 2 + 2 * (r + 1) + j) + 1 by omega,
            spiral, ihj (by omega), spiralStep_bottom hr1 (by omega)]
          ext <;> simp <;> ring
      have hend := hbot (2 * (r + 1) + 1) le_rfl
      have hidx : 4 * (r + 1) ^ 2 + 2 * (r + 1) + (2 * (r + 1) + 1) = (2 * (r + 2) - 1) ^ 2 := by
        have : 2 * (r + 2) - 1 = 2 * r + 3 := by omega
        rw [this]; ring
      rw [hidx] at hend
      rw [hend]
      ext <;> simp <;> ring

lemma spiral_right {r j : ℕ} (hr : 1 ≤ r) (hj : j ≤ 2 * r - 1) :
    spiral ((2 * r - 1) ^ 2 + j) = ((r : ℤ), -(r - 1 : ℤ) + j) := by
  induction j with
  | zero => simpa using spiral_shell_start r hr
  | succ j ih =>
    rw [show (2 * r - 1) ^ 2 + (j + 1) = ((2 * r - 1) ^ 2 + j) + 1 by omega,
      spiral, ih (by omega), spiralStep_right hr (by omega)]
    ext <;> simp <;> ring

lemma spiral_top {r j : ℕ} (hr : 1 ≤ r) (hj : j ≤ 2 * r) :
    spiral (4 * r ^ 2 - 2 * r + j) = ((r : ℤ) - j, (r : ℤ)) := by
  induction j with
  | zero =>
    have h := spiral_right hr (show 2 * r - 1 ≤ 2 * r - 1 from le_rfl)
    have hidx : (2 * r - 1) ^ 2 + (2 * r - 1) = 4 * r ^ 2 - 2 * r :=
      sq_two_mul_sub_one_add hr
    rw [hidx] at h
    simpa [h] using (show ((r : ℤ), -(r - 1 : ℤ) + (2 * r - 1 : ℕ)) = ((r : ℤ), (r : ℤ)) by
      ext <;> simp <;> omega)
  | succ j ih =>
    rw [show 4 * r ^ 2 - 2 * r + (j + 1) = (4 * r ^ 2 - 2 * r + j) + 1 by omega,
      spiral, ih (by omega), spiralStep_top hr (by omega)]
    ext <;> simp <;> ring

lemma spiral_left {r j : ℕ} (hr : 1 ≤ r) (hj : j ≤ 2 * r) :
    spiral (4 * r ^ 2 + j) = (-(r : ℤ), (r : ℤ) - j) := by
  induction j with
  | zero =>
    have h := spiral_top hr (show 2 * r ≤ 2 * r from le_rfl)
    have hidx : 4 * r ^ 2 - 2 * r + 2 * r = 4 * r ^ 2 := by
      have : 2 * r ≤ 4 * r ^ 2 := by nlinarith
      omega
    rw [hidx] at h
    simpa [h] using (show ((r : ℤ) - (2 * r : ℕ), (r : ℤ)) = (-(r : ℤ), (r : ℤ)) by
      ext <;> simp <;> omega)
  | succ j ih =>
    rw [show 4 * r ^ 2 + (j + 1) = (4 * r ^ 2 + j) + 1 by omega,
      spiral, ih (by omega), spiralStep_left hr (by omega)]
    ext <;> simp <;> ring

lemma spiral_bottom {r j : ℕ} (hr : 1 ≤ r) (hj : j ≤ 2 * r) :
    spiral (4 * r ^ 2 + 2 * r + j) = (-(r : ℤ) + j, -(r : ℤ)) := by
  induction j with
  | zero =>
    have h := spiral_left hr (show 2 * r ≤ 2 * r from le_rfl)
    simpa [h] using (show (-(r : ℤ), (r : ℤ) - (2 * r : ℕ)) = (-(r : ℤ), -(r : ℤ)) by
      ext <;> simp <;> omega)
  | succ j ih =>
    rw [show 4 * r ^ 2 + 2 * r + (j + 1) = (4 * r ^ 2 + 2 * r + j) + 1 by omega,
      spiral, ih (by omega), spiralStep_bottom hr (by omega)]
    ext <;> simp <;> ring

/-! ### Part 6: Queen positions and greedy placement -/

def q1 (n : ℕ) : ℕ := 4 * Y_rec n ^ 2 - 3 * Y_rec n - X_seq n
def q2 (n : ℕ) : ℕ := 4 * Y_rec n ^ 2 - Y_rec n - X_seq n
def q3 (n : ℕ) : ℕ := 4 * Y_rec n ^ 2 + Y_rec n - X_seq n
def q4 (n : ℕ) : ℕ := 4 * Y_rec n ^ 2 + 3 * Y_rec n - X_seq n

def Q_seq : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    match n % 4 with
    | 0 => q1 (n / 4 + 1)
    | 1 => q2 (n / 4 + 1)
    | 2 => q3 (n / 4 + 1)
    | _ => q4 (n / 4 + 1)

lemma spiral_q1 {n : ℕ} (hn : 1 ≤ n) :
    spiral (q1 n) = ((Y_rec n : ℤ), -(X_seq n : ℤ)) := by
  have hr : 1 ≤ Y_rec n := by have := Y_rec_ge_double n; omega
  have hx : X_seq n < Y_rec n := X_seq_lt_Y_rec hn
  have hx1 : 1 ≤ X_seq n := by
    have := X_seq_strictMono (show 0 < n by omega); simp [X_seq] at this; omega
  have h := spiral_right hr (j := Y_rec n - 1 - X_seq n) (by omega)
  have hidx : (2 * Y_rec n - 1) ^ 2 + (Y_rec n - 1 - X_seq n) = q1 n := by
    unfold q1
    have hsq := sq_two_mul_sub_one hr
    have h4 : 4 * Y_rec n ≤ 4 * Y_rec n ^ 2 := by nlinarith
    omega
  rw [hidx] at h
  rw [h]
  ext <;> simp <;> omega

lemma spiral_q2 {n : ℕ} (hn : 1 ≤ n) :
    spiral (q2 n) = ((X_seq n : ℤ), (Y_rec n : ℤ)) := by
  have hr : 1 ≤ Y_rec n := by have := Y_rec_ge_double n; omega
  have hx : X_seq n < Y_rec n := X_seq_lt_Y_rec hn
  have h := spiral_top hr (j := Y_rec n - X_seq n) (by omega)
  have hidx : 4 * Y_rec n ^ 2 - 2 * Y_rec n + (Y_rec n - X_seq n) = q2 n := by
    unfold q2
    have : 2 * Y_rec n ≤ 4 * Y_rec n ^ 2 := by nlinarith
    omega
  rw [hidx] at h
  rw [h]
  ext <;> simp <;> omega

lemma spiral_q3 {n : ℕ} (hn : 1 ≤ n) :
    spiral (q3 n) = (-(Y_rec n : ℤ), (X_seq n : ℤ)) := by
  have hr : 1 ≤ Y_rec n := by have := Y_rec_ge_double n; omega
  have hx : X_seq n < Y_rec n := X_seq_lt_Y_rec hn
  have h := spiral_left hr (j := Y_rec n - X_seq n) (by omega)
  have hidx : 4 * Y_rec n ^ 2 + (Y_rec n - X_seq n) = q3 n := by
    unfold q3; omega
  rw [hidx] at h
  rw [h]
  ext <;> simp <;> omega

lemma spiral_q4 {n : ℕ} (hn : 1 ≤ n) :
    spiral (q4 n) = (-(X_seq n : ℤ), -(Y_rec n : ℤ)) := by
  have hr : 1 ≤ Y_rec n := by have := Y_rec_ge_double n; omega
  have hx : X_seq n < Y_rec n := X_seq_lt_Y_rec hn
  have h := spiral_bottom hr (j := Y_rec n - X_seq n) (by omega)
  have hidx : 4 * Y_rec n ^ 2 + 2 * Y_rec n + (Y_rec n - X_seq n) = q4 n := by
    unfold q4; omega
  rw [hidx] at h
  rw [h]
  ext <;> simp <;> omega

lemma attacks_iff (p q : ℤ × ℤ) :
    attacks p q = true ↔ p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 - p.2 = q.1 - q.2 ∨ p.1 + p.2 = q.1 + q.2 := by
  unfold attacks
  simp [Bool.or_eq_true, beq_iff_eq, or_assoc]

lemma attacked_by_zero (p : ℤ × ℤ)
    (h : p.1 = 0 ∨ p.2 = 0 ∨ p.1 - p.2 = 0 ∨ p.1 + p.2 = 0) :
    attacks (spiral 0) p = true := by
  rw [attacks_iff, spiral]
  rcases h with h | h | h | h <;> simp [h] <;> omega

lemma attacked_by_four {k : ℕ} (hk : 1 ≤ k) (p : ℤ × ℤ)
    (h : p.1 = Y_rec k ∨ p.1 = -(Y_rec k : ℤ) ∨ p.1 = X_seq k ∨ p.1 = -(X_seq k : ℤ) ∨
         p.2 = Y_rec k ∨ p.2 = -(Y_rec k : ℤ) ∨ p.2 = X_seq k ∨ p.2 = -(X_seq k : ℤ) ∨
         p.1 - p.2 = D_seq k ∨ p.1 - p.2 = -(D_seq k : ℤ) ∨
         p.1 - p.2 = S_seq k ∨ p.1 - p.2 = -(S_seq k : ℤ) ∨
         p.1 + p.2 = D_seq k ∨ p.1 + p.2 = -(D_seq k : ℤ) ∨
         p.1 + p.2 = S_seq k ∨ p.1 + p.2 = -(S_seq k : ℤ)) :
    ∃ j ∈ [q1 k, q2 k, q3 k, q4 k], attacks (spiral j) p = true := by
  have hxlt : X_seq k < Y_rec k := X_seq_lt_Y_rec hk
  have hD : (D_seq k : ℤ) = (Y_rec k : ℤ) - (X_seq k : ℤ) := by
    unfold D_seq; omega
  have hS : (S_seq k : ℤ) = (Y_rec k : ℤ) + (X_seq k : ℤ) := by
    unfold S_seq; omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨q1 k, by simp, by rw [attacks_iff, spiral_q1 hk]; left; omega⟩
  · exact ⟨q3 k, by simp, by rw [attacks_iff, spiral_q3 hk]; left; omega⟩
  · exact ⟨q2 k, by simp, by rw [attacks_iff, spiral_q2 hk]; left; omega⟩
  · exact ⟨q4 k, by simp, by rw [attacks_iff, spiral_q4 hk]; left; omega⟩
  · exact ⟨q2 k, by simp, by rw [attacks_iff, spiral_q2 hk]; right; left; omega⟩
  · exact ⟨q4 k, by simp, by rw [attacks_iff, spiral_q4 hk]; right; left; omega⟩
  · exact ⟨q3 k, by simp, by rw [attacks_iff, spiral_q3 hk]; right; left; omega⟩
  · exact ⟨q1 k, by simp, by rw [attacks_iff, spiral_q1 hk]; right; left; omega⟩
  · exact ⟨q4 k, by simp, by rw [attacks_iff, spiral_q4 hk]; right; right; left; omega⟩
  · exact ⟨q2 k, by simp, by rw [attacks_iff, spiral_q2 hk]; right; right; left; omega⟩
  · exact ⟨q1 k, by simp, by rw [attacks_iff, spiral_q1 hk]; right; right; left; omega⟩
  · exact ⟨q3 k, by simp, by rw [attacks_iff, spiral_q3 hk]; right; right; left; omega⟩
  · exact ⟨q1 k, by simp, by rw [attacks_iff, spiral_q1 hk]; right; right; right; omega⟩
  · exact ⟨q3 k, by simp, by rw [attacks_iff, spiral_q3 hk]; right; right; right; omega⟩
  · exact ⟨q2 k, by simp, by rw [attacks_iff, spiral_q2 hk]; right; right; right; omega⟩
  · exact ⟨q4 k, by simp, by rw [attacks_iff, spiral_q4 hk]; right; right; right; omega⟩

lemma Q_seq_mem_four {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∀ j ∈ [q1 k, q2 k, q3 k, q4 k], j ∈ (List.range (4 * n + 1)).map Q_seq := by
  intro j hj
  simp only [List.mem_map, List.mem_range]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · refine ⟨4 * (k - 1) + 1, by omega, ?_⟩
    simp [Q_seq, Nat.mul_add_div, (show k - 1 + 1 = k by omega)]
  · refine ⟨4 * (k - 1) + 2, by omega, ?_⟩
    simp [Q_seq, (show (4 * (k - 1) + 1) % 4 = 1 by omega),
      (show (4 * (k - 1) + 1) / 4 = k - 1 by omega), (show k - 1 + 1 = k by omega)]
  · refine ⟨4 * (k - 1) + 3, by omega, ?_⟩
    simp [Q_seq, (show (4 * (k - 1) + 2) % 4 = 2 by omega),
      (show (4 * (k - 1) + 2) / 4 = k - 1 by omega), (show k - 1 + 1 = k by omega)]
  · refine ⟨4 * (k - 1) + 4, by omega, ?_⟩
    simp [Q_seq, (show (4 * (k - 1) + 3) % 4 = 3 by omega),
      (show (4 * (k - 1) + 3) / 4 = k - 1 by omega), (show k - 1 + 1 = k by omega)]

lemma attacked_of_small_diag {n : ℕ} (p : ℤ × ℤ)
    (hd : (0 < p.1 - p.2 ∧ p.1 - p.2 < D_seq (n + 1)) ∨
          (0 < p.2 - p.1 ∧ p.2 - p.1 < D_seq (n + 1)) ∨
          (0 < p.1 + p.2 ∧ p.1 + p.2 < D_seq (n + 1)) ∨
          (0 < -(p.1 + p.2) ∧ -(p.1 + p.2) < D_seq (n + 1))) :
    ∃ j ∈ (List.range (4 * n + 1)).map Q_seq, attacks (spiral j) p = true := by
  have helper : ∀ d : ℕ, 1 ≤ d → d < D_seq (n + 1) →
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ (D_seq k = d ∨ S_seq k = d) := by
    intro d hd1 hdlt
    rcases D_S_cover d hd1 with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · refine ⟨k, hk, ?_, Or.inr rfl⟩
      by_contra hgt
      have hge : n + 1 ≤ k := by omega
      have h1 : S_seq (n + 1) ≤ S_seq k := S_seq_strictMono.monotone hge
      have h2 : D_seq (n + 1) ≤ S_seq (n + 1) := by unfold D_seq S_seq; omega
      omega
    · refine ⟨k, hk, ?_, Or.inl rfl⟩
      by_contra hgt
      have hge : n + 1 ≤ k := by omega
      have h1 : D_seq (n + 1) ≤ D_seq k := D_seq_strictMono.monotone hge
      omega
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · lift (p.1 - p.2) to ℕ using (by omega) with d hd'
    rcases helper d (by omega) (by omega) with ⟨k, hk1, hkn, hds⟩
    rcases attacked_by_four hk1 p (by rcases hds with rfl | rfl <;> omega) with ⟨j, hj, hatt⟩
    exact ⟨j, Q_seq_mem_four hk1 hkn j hj, hatt⟩
  · lift (p.2 - p.1) to ℕ using (by omega) with d hd'
    rcases helper d (by omega) (by omega) with ⟨k, hk1, hkn, hds⟩
    rcases attacked_by_four hk1 p (by rcases hds with rfl | rfl <;> omega) with ⟨j, hj, hatt⟩
    exact ⟨j, Q_seq_mem_four hk1 hkn j hj, hatt⟩
  · lift (p.1 + p.2) to ℕ using (by omega) with d hd'
    rcases helper d (by omega) (by omega) with ⟨k, hk1, hkn, hds⟩
    rcases attacked_by_four hk1 p (by rcases hds with rfl | rfl <;> omega) with ⟨j, hj, hatt⟩
    exact ⟨j, Q_seq_mem_four hk1 hkn j hj, hatt⟩
  · lift -(p.1 + p.2) to ℕ using (by omega) with d hd'
    rcases helper d (by omega) (by omega) with ⟨k, hk1, hkn, hds⟩
    rcases attacked_by_four hk1 p (by rcases hds with rfl | rfl <;> omega) with ⟨j, hj, hatt⟩
    exact ⟨j, Q_seq_mem_four hk1 hkn j hj, hatt⟩

lemma attacked_on_intermediate_shell {n r : ℕ} (hr1 : 1 ≤ r) (hrlt : r < Y_rec (n + 1))
    (p : ℤ × ℤ) (hp : (p.1 = r ∨ p.1 = -(r : ℤ)) ∧ -(r : ℤ) ≤ p.2 ∧ p.2 ≤ r ∨
                       (p.2 = r ∨ p.2 = -(r : ℤ)) ∧ -(r : ℤ) ≤ p.1 ∧ p.1 ≤ r) :
    ∃ j ∈ (List.range (4 * n + 1)).map Q_seq, attacks (spiral j) p = true := by
  have hzero : (0 : ℕ) ∈ (List.range (4 * n + 1)).map Q_seq :=
    List.mem_map.2 ⟨0, List.mem_range.2 (by omega), rfl⟩
  -- Symmetry: handle both (|p.1| = r, |p.2| ≤ r) and (|p.2| = r, |p.1| ≤ r)
  have hcoord : ∀ a : ℕ, 1 ≤ a → a < r →
      (∃ k, 1 ≤ k ∧ k ≤ n ∧ (X_seq k = a ∨ Y_rec k = a)) ∨ (r - a < D_seq (n + 1)) := by
    intro a ha1 halt
    rcases X_Y_cover a ha1 with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · left
      refine ⟨k, hk, ?_, Or.inr rfl⟩
      by_contra hgt
      have : Y_rec (n + 1) ≤ Y_rec k := Y_rec_strictMono.monotone (by omega)
      omega
    · by_cases hkn : k ≤ n
      · exact Or.inl ⟨k, hk, hkn, Or.inl rfl⟩
      · right
        have hge : X_seq (n + 1) ≤ X_seq k := X_seq_strictMono.monotone (by omega)
        unfold D_seq
        omega
  rcases hp with ⟨hx, hy1, hy2⟩ | ⟨hy, hx1, hx2⟩
  · by_cases hy0 : p.2 = 0 ∨ p.2 = r ∨ p.2 = -(r : ℤ)
    · refine ⟨0, hzero, attacked_by_zero p ?_⟩
      rcases hx with hx | hx <;> rcases hy0 with h | h | h <;> omega
    · have ha1 : 1 ≤ p.2.natAbs := by omega
      have halt : p.2.natAbs < r := by omega
      rcases hcoord p.2.natAbs ha1 halt with ⟨k, hk1, hkn, hxy⟩ | hdiag
      · rcases attacked_by_four hk1 p (by
          rcases hxy with hxy | hxy
          · rcases le_or_gt 0 p.2 with hpos | hneg
            · simp only [show p.2 = (X_seq k : ℤ) by omega, true_or, or_true]
            · simp only [show p.2 = -(X_seq k : ℤ) by omega, true_or, or_true]
          · rcases le_or_gt 0 p.2 with hpos | hneg
            · simp only [show p.2 = (Y_rec k : ℤ) by omega, true_or, or_true]
            · simp only [show p.2 = -(Y_rec k : ℤ) by omega, true_or, or_true]) with ⟨j, hj, hatt⟩
        exact ⟨j, Q_seq_mem_four hk1 hkn j hj, hatt⟩
      · apply attacked_of_small_diag p
        rcases hx with hx | hx <;> rcases le_or_gt 0 p.2 with hpos | hneg
        · left; omega
        · right; right; left; omega
        · right; right; right; omega
        · right; left; omega
  · by_cases hx0 : p.1 = 0 ∨ p.1 = r ∨ p.1 = -(r : ℤ)
    · refine ⟨0, hzero, attacked_by_zero p ?_⟩
      rcases hy with hy | hy <;> rcases hx0 with h | h | h <;> omega
    · have ha1 : 1 ≤ p.1.natAbs := by omega
      have halt : p.1.natAbs < r := by omega
      rcases hcoord p.1.natAbs ha1 halt with ⟨k, hk1, hkn, hxy⟩ | hdiag
      · rcases attacked_by_four hk1 p (by
          rcases hxy with hxy | hxy
          · rcases le_or_gt 0 p.1 with hpos | hneg
            · simp only [show p.1 = (X_seq k : ℤ) by omega, true_or, or_true]
            · simp only [show p.1 = -(X_seq k : ℤ) by omega, true_or, or_true]
          · rcases le_or_gt 0 p.1 with hpos | hneg
            · simp only [show p.1 = (Y_rec k : ℤ) by omega, true_or, or_true]
            · simp only [show p.1 = -(Y_rec k : ℤ) by omega, true_or, or_true]) with ⟨j, hj, hatt⟩
        exact ⟨j, Q_seq_mem_four hk1 hkn j hj, hatt⟩
      · apply attacked_of_small_diag p
        rcases hy with hy | hy <;> rcases le_or_gt 0 p.1 with hpos | hneg
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega
        · left; omega

lemma not_attacked_by_prev {n : ℕ} (p : ℤ × ℤ)
    (h1 : p.1 = Y_rec (n + 1) ∨ p.1 = -(Y_rec (n + 1) : ℤ) ∨
          p.1 = X_seq (n + 1) ∨ p.1 = -(X_seq (n + 1) : ℤ))
    (h2 : p.2 = Y_rec (n + 1) ∨ p.2 = -(Y_rec (n + 1) : ℤ) ∨
          p.2 = X_seq (n + 1) ∨ p.2 = -(X_seq (n + 1) : ℤ))
    (h3 : p.1 - p.2 = D_seq (n + 1) ∨ p.1 - p.2 = -(D_seq (n + 1) : ℤ) ∨
          p.1 - p.2 = S_seq (n + 1) ∨ p.1 - p.2 = -(S_seq (n + 1) : ℤ))
    (h4 : p.1 + p.2 = D_seq (n + 1) ∨ p.1 + p.2 = -(D_seq (n + 1) : ℤ) ∨
          p.1 + p.2 = S_seq (n + 1) ∨ p.1 + p.2 = -(S_seq (n + 1) : ℤ)) :
    ∀ j ∈ (List.range (4 * n + 1)).map Q_seq, attacks (spiral j) p = false := by
  intro j hj
  rw [Bool.eq_false_iff]
  intro hatt
  rw [attacks_iff] at hatt
  simp only [List.mem_map, List.mem_range] at hj
  rcases hj with ⟨i, hi, rfl⟩
  have hYpos : 1 ≤ Y_rec (n + 1) := by have := Y_rec_ge_double (n + 1); omega
  have hXpos : 1 ≤ X_seq (n + 1) := by
    have := X_seq_strictMono (show 0 < n + 1 by omega); simp [X_seq] at this; omega
  have hDpos : 1 ≤ D_seq (n + 1) := by
    unfold D_seq; have := X_seq_lt_Y_rec (show 1 ≤ n + 1 by omega); omega
  have hSpos : 1 ≤ S_seq (n + 1) := by have := S_seq_ge_triple (n + 1); omega
  match i with
  | 0 =>
    simp only [Q_seq, spiral] at hatt
    rcases hatt with ha | ha | ha | ha
    · rcases h1 with h | h | h | h <;> omega
    · rcases h2 with h | h | h | h <;> omega
    · rcases h3 with h | h | h | h <;> omega
    · rcases h4 with h | h | h | h <;> omega
  | m + 1 =>
    let k := m / 4 + 1
    have hk1 : 1 ≤ k := by omega
    have hkn : k ≤ n := by omega
    have hYlt : Y_rec k < Y_rec (n + 1) := Y_rec_strictMono (by omega)
    have hXlt : X_seq k < X_seq (n + 1) := X_seq_strictMono (by omega)
    have hDlt : D_seq k < D_seq (n + 1) := D_seq_strictMono (by omega)
    have hSlt : S_seq k < S_seq (n + 1) := S_seq_strictMono (by omega)
    have hXY1 : X_seq k ≠ Y_rec (n + 1) := X_Y_disjoint hk1 (by omega)
    have hXY2 : X_seq (n + 1) ≠ Y_rec k := X_Y_disjoint (by omega) hk1
    have hDS1 : D_seq k ≠ S_seq (n + 1) := D_S_disjoint hk1 (by omega)
    have hDS2 : D_seq (n + 1) ≠ S_seq k := D_S_disjoint (by omega) hk1
    have hDk : (D_seq k : ℤ) = (Y_rec k : ℤ) - (X_seq k : ℤ) := by
      unfold D_seq; have := X_seq_lt_Y_rec hk1; omega
    have hSk : (S_seq k : ℤ) = (Y_rec k : ℤ) + (X_seq k : ℤ) := by
      unfold S_seq; omega
    have hQ : spiral (Q_seq (m + 1)) = ((Y_rec k : ℤ), -(X_seq k : ℤ)) ∨
              spiral (Q_seq (m + 1)) = ((X_seq k : ℤ), (Y_rec k : ℤ)) ∨
              spiral (Q_seq (m + 1)) = (-(Y_rec k : ℤ), (X_seq k : ℤ)) ∨
              spiral (Q_seq (m + 1)) = (-(X_seq k : ℤ), -(Y_rec k : ℤ)) := by
      have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm
      · simp only [Q_seq, hm]; exact Or.inl (spiral_q1 hk1)
      · simp only [Q_seq, hm]; exact Or.inr (Or.inl (spiral_q2 hk1))
      · simp only [Q_seq, hm]; exact Or.inr (Or.inr (Or.inl (spiral_q3 hk1)))
      · simp only [Q_seq, hm]; exact Or.inr (Or.inr (Or.inr (spiral_q4 hk1)))
    rcases hQ with hq | hq | hq | hq <;> rw [hq] at hatt <;>
    rcases hatt with ha | ha | ha | ha
    · rcases h1 with h | h | h | h <;> omega
    · rcases h2 with h | h | h | h <;> omega
    · rcases h3 with h | h | h | h <;> omega
    · rcases h4 with h | h | h | h <;> omega
    · rcases h1 with h | h | h | h <;> omega
    · rcases h2 with h | h | h | h <;> omega
    · rcases h3 with h | h | h | h <;> omega
    · rcases h4 with h | h | h | h <;> omega
    · rcases h1 with h | h | h | h <;> omega
    · rcases h2 with h | h | h | h <;> omega
    · rcases h3 with h | h | h | h <;> omega
    · rcases h4 with h | h | h | h <;> omega
    · rcases h1 with h | h | h | h <;> omega
    · rcases h2 with h | h | h | h <;> omega
    · rcases h3 with h | h | h | h <;> omega
    · rcases h4 with h | h | h | h <;> omega

lemma queensUpTo_skip {a b : ℕ} (hab : a ≤ b)
    (h : ∀ m, a < m → m ≤ b → ∃ k ∈ queensUpTo a, attacks (spiral k) (spiral m) = true) :
    queensUpTo b = queensUpTo a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hprev : queensUpTo b = queensUpTo a :=
        ih (by omega) (fun m hm1 hm2 => h m hm1 (by omega))
      rw [queensUpTo, hprev]
      rcases h (b + 1) (by omega) le_rfl with ⟨k, hk, hatt⟩
      have hall : (queensUpTo a).all (fun k => !attacks (spiral k) (spiral (b + 1))) = false := by
        rw [List.all_eq_false]
        exact ⟨k, hk, by simp [hatt]⟩
      rw [hall]
      rfl

lemma queensUpTo_add (m : ℕ)
    (h : ∀ k ∈ queensUpTo m, attacks (spiral k) (spiral (m + 1)) = false) :
    queensUpTo (m + 1) = queensUpTo m ++ [m + 1] := by
  rw [queensUpTo]
  have hall : (queensUpTo m).all (fun k => !attacks (spiral k) (spiral (m + 1))) = true := by
    rw [List.all_eq_true]
    intro k hk
    simp [h k hk]
  rw [hall]
  rfl

lemma spiral_mem_shell {m : ℕ} (hm : 1 ≤ m) :
    ∃ r, 1 ≤ r ∧ (2 * r - 1) ^ 2 ≤ m ∧ m < (2 * r + 1) ^ 2 ∧
      (( (spiral m).1 = r ∨ (spiral m).1 = -(r : ℤ)) ∧ -(r : ℤ) ≤ (spiral m).2 ∧ (spiral m).2 ≤ r ∨
       ( (spiral m).2 = r ∨ (spiral m).2 = -(r : ℤ)) ∧ -(r : ℤ) ≤ (spiral m).1 ∧ (spiral m).1 ≤ r) := by
  let s := Nat.sqrt m
  let r := (s + 1) / 2
  have hs1 : 1 ≤ s := Nat.sqrt_pos.2 (by omega)
  have hr1 : 1 ≤ r := by omega
  have hs_lo : s * s ≤ m := Nat.sqrt_le m
  have hs_hi : m < (s + 1) * (s + 1) := Nat.lt_succ_sqrt m
  have hlo : (2 * r - 1) ^ 2 ≤ m := by
    have : 2 * r - 1 ≤ s := by omega
    nlinarith
  have hhi : m < (2 * r + 1) ^ 2 := by
    have : s + 1 ≤ 2 * r + 1 := by omega
    nlinarith
  refine ⟨r, hr1, hlo, hhi, ?_⟩
  by_cases h1 : m ≤ 4 * r ^ 2 - 2 * r
  · have hj : m - (2 * r - 1) ^ 2 ≤ 2 * r - 1 := by
      have := sq_two_mul_sub_one_add hr1
      omega
    have hsp := spiral_right hr1 hj
    rw [Nat.add_sub_cancel' hlo] at hsp
    rw [hsp]; left; refine ⟨Or.inl rfl, by omega, by omega⟩
  · by_cases h2 : m ≤ 4 * r ^ 2
    · have h2lo : 4 * r ^ 2 - 2 * r ≤ m := by omega
      have hj : m - (4 * r ^ 2 - 2 * r) ≤ 2 * r := by omega
      have hsp := spiral_top hr1 hj
      rw [Nat.add_sub_cancel' h2lo] at hsp
      rw [hsp]; right; refine ⟨Or.inl rfl, by omega, by omega⟩
    · by_cases h3 : m ≤ 4 * r ^ 2 + 2 * r
      · have h3lo : 4 * r ^ 2 ≤ m := by omega
        have hj : m - 4 * r ^ 2 ≤ 2 * r := by omega
        have hsp := spiral_left hr1 hj
        rw [Nat.add_sub_cancel' h3lo] at hsp
        rw [hsp]; left; refine ⟨Or.inr rfl, by omega, by omega⟩
      · have h4lo : 4 * r ^ 2 + 2 * r ≤ m := by omega
        have hj : m - (4 * r ^ 2 + 2 * r) ≤ 2 * r := by
          have : (2 * r + 1) ^ 2 = 4 * r ^ 2 + 4 * r + 1 := by ring
          omega
        have hsp := spiral_bottom hr1 hj
        rw [Nat.add_sub_cancel' h4lo] at hsp
        rw [hsp]; right; refine ⟨Or.inr rfl, by omega, by omega⟩

lemma queensUpTo_add_of_prev {m : ℕ} {l : List ℕ} (hm : 1 ≤ m)
    (hprev : queensUpTo (m - 1) = l)
    (h : ∀ k ∈ l, attacks (spiral k) (spiral m) = false) :
    queensUpTo m = l ++ [m] := by
  have heq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  rw [← heq, queensUpTo_add, hprev]
  intro k hk
  rw [hprev] at hk
  rw [heq]
  exact h k hk

lemma queensUpTo_shell (n : ℕ) :
    queensUpTo ((2 * Y_rec n + 1) ^ 2 - 1) = (List.range (4 * n + 1)).map Q_seq := by
  induction n with
  | zero =>
    simp [Y_rec, queensUpTo, Q_seq]
  | succ n ih =>
    let prev := (List.range (4 * n + 1)).map Q_seq
    let r := Y_rec (n + 1)
    let x := X_seq (n + 1)
    have hr : 2 ≤ r := by have := Y_rec_ge_double (n + 1); omega
    have hxlt : x < r := X_seq_lt_Y_rec (by omega)
    have hx1 : 1 ≤ x := by
      have := X_seq_strictMono (show 0 < n + 1 by omega); simp [X_seq] at this; omega
    have hYlt : Y_rec n < r := Y_rec_strictMono (by omega)
    have hq1 : q1 (n + 1) = 4 * r ^ 2 - 3 * r - x := rfl
    have hq2 : q2 (n + 1) = 4 * r ^ 2 - r - x := rfl
    have hq3 : q3 (n + 1) = 4 * r ^ 2 + r - x := rfl
    have hq4 : q4 (n + 1) = 4 * r ^ 2 + 3 * r - x := rfl
    have hsq : 4 * r ≤ 4 * r ^ 2 := by nlinarith
    have hprev_end : (2 * Y_rec n + 1) ^ 2 - 1 < q1 (n + 1) := by
      have h1 : (2 * Y_rec n + 1) ^ 2 ≤ (2 * r - 1) ^ 2 := by
        have : 2 * Y_rec n + 1 ≤ 2 * r - 1 := by omega
        nlinarith
      have h2 := sq_two_mul_sub_one (show 1 ≤ r by omega)
      omega
    -- Step 1: Skip everything from (2 * Y_rec n + 1)^2 to q1 (n + 1) - 1
    have hskip1 : queensUpTo (q1 (n + 1) - 1) = prev := by
      show queensUpTo (q1 (n + 1) - 1) = (List.range (4 * n + 1)).map Q_seq
      rw [← ih]
      apply queensUpTo_skip (by omega)
      intro m hm1 hm2
      rw [ih]
      by_cases hshell : m < (2 * r - 1) ^ 2
      · rcases spiral_mem_shell (m := m) (by omega) with ⟨r', hr'1, hr'lo, _, hr'p⟩
        have hr'lt : r' < r := by
          by_contra hge
          have : 2 * r - 1 ≤ 2 * r' - 1 := by omega
          have : (2 * r - 1) ^ 2 ≤ (2 * r' - 1) ^ 2 := by nlinarith
          omega
        exact attacked_on_intermediate_shell hr'1 hr'lt (spiral m) hr'p
      · have hlo : (2 * r - 1) ^ 2 ≤ m := by omega
        have hj : m - (2 * r - 1) ^ 2 < r - 1 - x := by
          have := sq_two_mul_sub_one (show 1 ≤ r by omega)
          omega
        have hsp := spiral_right (show 1 ≤ r by omega) (show m - (2 * r - 1) ^ 2 ≤ 2 * r - 1 by omega)
        rw [Nat.add_sub_cancel' hlo] at hsp
        apply attacked_of_small_diag (spiral m)
        rw [hsp]
        right; right; left
        unfold D_seq
        omega
    -- Step 2: Add q1 (n + 1)
    have hadd1 : queensUpTo (q1 (n + 1)) = prev ++ [q1 (n + 1)] := by
      refine queensUpTo_add_of_prev (by omega) hskip1 ?_
      rw [spiral_q1 (by omega)]
      apply not_attacked_by_prev
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
      · right; right; left; unfold S_seq; omega
      · left; unfold D_seq; omega
    -- Step 3: Skip from q1 (n + 1) + 1 to q2 (n + 1) - 1
    have hq12 : q1 (n + 1) < q2 (n + 1) := by omega
    have hskip2 : queensUpTo (q2 (n + 1) - 1) = prev ++ [q1 (n + 1)] := by
      rw [← hadd1]
      apply queensUpTo_skip (by omega)
      intro m hm1 hm2
      rw [hadd1]
      by_cases hedge : m ≤ 4 * r ^ 2 - 2 * r
      · refine ⟨q1 (n + 1), by simp, ?_⟩
        have hlo : (2 * r - 1) ^ 2 ≤ m := by
          have := sq_two_mul_sub_one (show 1 ≤ r by omega)
          omega
        have hj : m - (2 * r - 1) ^ 2 ≤ 2 * r - 1 := by
          have := sq_two_mul_sub_one (show 1 ≤ r by omega)
          omega
        have hsp := spiral_right (show 1 ≤ r by omega) hj
        rw [Nat.add_sub_cancel' hlo] at hsp
        rw [attacks_iff, spiral_q1 (by omega), hsp]
        exact Or.inl rfl
      · have hlo : 4 * r ^ 2 - 2 * r ≤ m := by omega
        have hj : m - (4 * r ^ 2 - 2 * r) < r - x := by omega
        have hsp := spiral_top (show 1 ≤ r by omega) (show m - (4 * r ^ 2 - 2 * r) ≤ 2 * r by omega)
        rw [Nat.add_sub_cancel' hlo] at hsp
        rcases attacked_of_small_diag (n := n) (spiral m) (by
          rw [hsp]; right; left; unfold D_seq; omega) with ⟨k, hk, hatt⟩
        exact ⟨k, List.mem_append_left _ hk, hatt⟩
    -- Step 4: Add q2 (n + 1)
    have hadd2 : queensUpTo (q2 (n + 1)) = prev ++ [q1 (n + 1), q2 (n + 1)] := by
      have h := queensUpTo_add_of_prev (m := q2 (n + 1)) (by omega) hskip2 (by
        rw [spiral_q2 (by omega)]
        intro k hk
        simp only [List.mem_append, List.mem_singleton] at hk
        rcases hk with hk | rfl
        · exact not_attacked_by_prev _
            (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)
            (Or.inr (Or.inl (by unfold D_seq; omega)))
            (Or.inr (Or.inr (Or.inl (by unfold S_seq; omega)))) k hk
        · rw [Bool.eq_false_iff]; intro h
          rw [attacks_iff, spiral_q1 (by omega)] at h
          rcases h with h | h | h | h <;> omega)
      simpa [List.append_assoc] using h
    -- Step 5: Skip from q2 (n + 1) + 1 to q3 (n + 1) - 1
    have hq23 : q2 (n + 1) < q3 (n + 1) := by omega
    have hskip3 : queensUpTo (q3 (n + 1) - 1) = prev ++ [q1 (n + 1), q2 (n + 1)] := by
      rw [← hadd2]
      apply queensUpTo_skip (by omega)
      intro m hm1 hm2
      rw [hadd2]
      by_cases hedge : m ≤ 4 * r ^ 2
      · refine ⟨q2 (n + 1), by simp, ?_⟩
        have hlo : 4 * r ^ 2 - 2 * r ≤ m := by omega
        have hj : m - (4 * r ^ 2 - 2 * r) ≤ 2 * r := by omega
        have hsp := spiral_top (show 1 ≤ r by omega) hj
        rw [Nat.add_sub_cancel' hlo] at hsp
        rw [attacks_iff, spiral_q2 (by omega), hsp]
        exact Or.inr (Or.inl rfl)
      · have hlo : 4 * r ^ 2 ≤ m := by omega
        have hj : m - 4 * r ^ 2 < r - x := by omega
        have hsp := spiral_left (show 1 ≤ r by omega) (show m - 4 * r ^ 2 ≤ 2 * r by omega)
        rw [Nat.add_sub_cancel' hlo] at hsp
        rcases attacked_of_small_diag (n := n) (spiral m) (by
          rw [hsp]; right; right; right; unfold D_seq; omega) with ⟨k, hk, hatt⟩
        exact ⟨k, List.mem_append_left _ hk, hatt⟩
    -- Step 6: Add q3 (n + 1)
    have hadd3 : queensUpTo (q3 (n + 1)) = prev ++ [q1 (n + 1), q2 (n + 1), q3 (n + 1)] := by
      have h := queensUpTo_add_of_prev (m := q3 (n + 1)) (by omega) hskip3 (by
        rw [spiral_q3 (by omega)]
        intro k hk
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with hk | rfl | rfl
        · exact not_attacked_by_prev _
            (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
            (Or.inr (Or.inr (Or.inr (by unfold S_seq; omega))))
            (Or.inr (Or.inl (by unfold D_seq; omega))) k hk
        · rw [Bool.eq_false_iff]; intro h
          rw [attacks_iff, spiral_q1 (by omega)] at h
          rcases h with h | h | h | h <;> omega
        · rw [Bool.eq_false_iff]; intro h
          rw [attacks_iff, spiral_q2 (by omega)] at h
          rcases h with h | h | h | h <;> omega)
      simpa [List.append_assoc] using h
    -- Step 7: Skip from q3 (n + 1) + 1 to q4 (n + 1) - 1
    have hq34 : q3 (n + 1) < q4 (n + 1) := by omega
    have hskip4 : queensUpTo (q4 (n + 1) - 1) = prev ++ [q1 (n + 1), q2 (n + 1), q3 (n + 1)] := by
      rw [← hadd3]
      apply queensUpTo_skip (by omega)
      intro m hm1 hm2
      rw [hadd3]
      by_cases hedge : m ≤ 4 * r ^ 2 + 2 * r
      · refine ⟨q3 (n + 1), by simp, ?_⟩
        have hlo : 4 * r ^ 2 ≤ m := by omega
        have hj : m - 4 * r ^ 2 ≤ 2 * r := by omega
        have hsp := spiral_left (show 1 ≤ r by omega) hj
        rw [Nat.add_sub_cancel' hlo] at hsp
        rw [attacks_iff, spiral_q3 (by omega), hsp]
        exact Or.inl rfl
      · have hlo : 4 * r ^ 2 + 2 * r ≤ m := by omega
        have hj : m - (4 * r ^ 2 + 2 * r) < r - x := by omega
        have hsp := spiral_bottom (show 1 ≤ r by omega) (show m - (4 * r ^ 2 + 2 * r) ≤ 2 * r by omega)
        rw [Nat.add_sub_cancel' hlo] at hsp
        rcases attacked_of_small_diag (n := n) (spiral m) (by
          rw [hsp]; left; unfold D_seq; omega) with ⟨k, hk, hatt⟩
        exact ⟨k, List.mem_append_left _ hk, hatt⟩
    -- Step 8: Add q4 (n + 1)
    have hadd4 : queensUpTo (q4 (n + 1)) =
        prev ++ [q1 (n + 1), q2 (n + 1), q3 (n + 1), q4 (n + 1)] := by
      have h := queensUpTo_add_of_prev (m := q4 (n + 1)) (by omega) hskip4 (by
        rw [spiral_q4 (by omega)]
        intro k hk
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with hk | rfl | rfl | rfl
        · exact not_attacked_by_prev _
            (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl))
            (Or.inl (by unfold D_seq; omega))
            (Or.inr (Or.inr (Or.inr (by unfold S_seq; omega)))) k hk
        · rw [Bool.eq_false_iff]; intro h
          rw [attacks_iff, spiral_q1 (by omega)] at h
          rcases h with h | h | h | h <;> omega
        · rw [Bool.eq_false_iff]; intro h
          rw [attacks_iff, spiral_q2 (by omega)] at h
          rcases h with h | h | h | h <;> omega
        · rw [Bool.eq_false_iff]; intro h
          rw [attacks_iff, spiral_q3 (by omega)] at h
          rcases h with h | h | h | h <;> omega)
      simpa [List.append_assoc] using h
    -- Step 9: Skip rest of bottom edge up to (2 * r + 1)^2 - 1
    have hskip5 : queensUpTo ((2 * r + 1) ^ 2 - 1) =
        prev ++ [q1 (n + 1), q2 (n + 1), q3 (n + 1), q4 (n + 1)] := by
      have hexp : (2 * r + 1) ^ 2 = 4 * r ^ 2 + 4 * r + 1 := by ring
      rw [← hadd4]
      apply queensUpTo_skip (by omega)
      intro m hm1 hm2
      rw [hadd4]
      refine ⟨q4 (n + 1), by simp, ?_⟩
      have hlo : 4 * r ^ 2 + 2 * r ≤ m := by omega
      have hj : m - (4 * r ^ 2 + 2 * r) ≤ 2 * r := by omega
      have hsp := spiral_bottom (show 1 ≤ r by omega) hj
      rw [Nat.add_sub_cancel' hlo] at hsp
      rw [attacks_iff, spiral_q4 (by omega), hsp]
      exact Or.inr (Or.inl rfl)
    rw [hskip5]
    have hrange : List.range (4 * (n + 1) + 1) =
        List.range (4 * n + 1) ++ [4 * n + 1, 4 * n + 2, 4 * n + 3, 4 * n + 4] := by
      rw [show 4 * (n + 1) + 1 = ((((4 * n + 1) + 1) + 1) + 1) + 1 by omega]
      simp [List.range_succ, List.append_assoc]
    rw [hrange, List.map_append]
    congr 1
    simp [Q_seq, (show (4 * n) % 4 = 0 by omega), (show (4 * n) / 4 = n by omega),
      (show (4 * n + 1) % 4 = 1 by omega), (show (4 * n + 1) / 4 = n by omega),
      (show (4 * n + 2) % 4 = 2 by omega), (show (4 * n + 2) / 4 = n by omega),
      (show (4 * n + 3) % 4 = 3 by omega), (show (4 * n + 3) / 4 = n by omega)]

/-! ### Part 7: Connecting queensUpTo, isQueen, A273059, and A275916 -/

lemma Q_seq_strictMono : StrictMono Q_seq := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  match i with
  | 0 =>
    simp only [Q_seq, Nat.zero_mod, Nat.zero_div, zero_add]
    unfold q1
    have hY : Y_rec 1 = 2 := rfl
    have hX : X_seq 1 = 1 := rfl
    rw [hY, hX]
    norm_num
  | m + 1 =>
    have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · have hm1 : (m + 1) % 4 = 1 := by omega
      have hd : (m + 1) / 4 = m / 4 := by omega
      simp only [Q_seq, hm, hm1, hd]
      unfold q1 q2
      have hY : 2 ≤ Y_rec (m / 4 + 1) := by have := Y_rec_ge_double (m / 4 + 1); omega
      have hX : X_seq (m / 4 + 1) < Y_rec (m / 4 + 1) := X_seq_lt_Y_rec (show 1 ≤ m / 4 + 1 by omega)
      have hsq : 4 * Y_rec (m / 4 + 1) ≤ 4 * Y_rec (m / 4 + 1) ^ 2 := by nlinarith
      omega
    · have hm1 : (m + 1) % 4 = 2 := by omega
      have hd : (m + 1) / 4 = m / 4 := by omega
      simp only [Q_seq, hm, hm1, hd]
      unfold q2 q3
      have hY : 2 ≤ Y_rec (m / 4 + 1) := by have := Y_rec_ge_double (m / 4 + 1); omega
      have hX : X_seq (m / 4 + 1) < Y_rec (m / 4 + 1) := X_seq_lt_Y_rec (show 1 ≤ m / 4 + 1 by omega)
      have hsq : 4 * Y_rec (m / 4 + 1) ≤ 4 * Y_rec (m / 4 + 1) ^ 2 := by nlinarith
      omega
    · have hm1 : (m + 1) % 4 = 3 := by omega
      have hd : (m + 1) / 4 = m / 4 := by omega
      simp only [Q_seq, hm, hm1, hd]
      unfold q3 q4
      have hY : 2 ≤ Y_rec (m / 4 + 1) := by have := Y_rec_ge_double (m / 4 + 1); omega
      have hX : X_seq (m / 4 + 1) < Y_rec (m / 4 + 1) := X_seq_lt_Y_rec (show 1 ≤ m / 4 + 1 by omega)
      have hsq : 4 * Y_rec (m / 4 + 1) ≤ 4 * Y_rec (m / 4 + 1) ^ 2 := by nlinarith
      omega
    · have hm1 : (m + 1) % 4 = 0 := by omega
      have hd : (m + 1) / 4 = m / 4 + 1 := by omega
      simp only [Q_seq, hm, hm1, hd]
      unfold q4 q1
      have h1 : Y_rec (m / 4 + 1) < Y_rec (m / 4 + 1 + 1) := Y_rec_strictMono (by omega)
      have h2 : 2 ≤ Y_rec (m / 4 + 1) := by have := Y_rec_ge_double (m / 4 + 1); omega
      have h3 : X_seq (m / 4 + 1 + 1) < Y_rec (m / 4 + 1 + 1) := X_seq_lt_Y_rec (show 1 ≤ m / 4 + 1 + 1 by omega)
      have hsq : 4 * Y_rec (m / 4 + 1) ^ 2 + 3 * Y_rec (m / 4 + 1) + 4 * Y_rec (m / 4 + 1 + 1) ≤
          4 * Y_rec (m / 4 + 1 + 1) ^ 2 := by nlinarith
      omega

lemma queensUpTo_mem_le {n k : ℕ} (hk : k ∈ queensUpTo n) : k ≤ n := by
  induction n with
  | zero =>
    simp [queensUpTo] at hk
    omega
  | succ n ih =>
    simp only [queensUpTo] at hk
    split_ifs at hk
    · simp only [List.mem_append, List.mem_singleton] at hk
      rcases hk with hk | rfl
      · exact Nat.le_succ_of_le (ih hk)
      · exact le_rfl
    · exact Nat.le_succ_of_le (ih hk)

lemma queensUpTo_mem_iff_of_le {k m : ℕ} (hkm : k ≤ m) :
    k ∈ queensUpTo k ↔ k ∈ queensUpTo m := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · rw [ih (by omega)]
      simp only [queensUpTo]
      split_ifs
      · simp only [List.mem_append, List.mem_singleton]
        constructor
        · exact Or.inl
        · rintro (h | h)
          · exact h
          · omega
      · rfl

lemma isQueen_iff_exists_Q_seq (k : ℕ) :
    isQueen k = true ↔ ∃ i, Q_seq i = k := by
  unfold isQueen
  rw [decide_eq_true_eq]
  constructor
  · intro hk
    have hle : k ≤ (2 * Y_rec k + 1) ^ 2 - 1 := by
      have := Y_rec_ge_double k
      have : (2 * Y_rec k + 1) ^ 2 = 4 * Y_rec k ^ 2 + 4 * Y_rec k + 1 := by ring
      omega
    rw [queensUpTo_mem_iff_of_le hle, queensUpTo_shell] at hk
    simp only [List.mem_map, List.mem_range] at hk
    rcases hk with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    let n := i
    have hi : i < 4 * n + 1 := by omega
    have hmem : Q_seq i ∈ queensUpTo ((2 * Y_rec n + 1) ^ 2 - 1) := by
      rw [queensUpTo_shell]
      exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
    have hle : Q_seq i ≤ (2 * Y_rec n + 1) ^ 2 - 1 := queensUpTo_mem_le hmem
    exact (queensUpTo_mem_iff_of_le hle).2 hmem

lemma A273059_eq_Q_seq (i : ℕ) : A273059 i = Q_seq i := by
  unfold A273059
  exact nth_eq_of_strictMono Q_seq_strictMono isQueen_iff_exists_Q_seq i

end OMA.P_oeis_a275916

theorem OMA.solution : type_of% @OMA.S_oeis_a275916.main := by
  intro n
  rw [A275916, OMA.P_oeis_a275916.A273059_eq_Q_seq, OMA.P_oeis_a275916.X_rec_eq_X_seq]
  match n with
  | 0 => simp [OMA.P_oeis_a275916.Q_seq, OMA.P_oeis_a275916.X_seq, Y_rec]
  | n + 1 =>
    have hQ : OMA.P_oeis_a275916.Q_seq (4 * (n + 1)) = OMA.P_oeis_a275916.q4 (n + 1) := by
      rw [show 4 * (n + 1) = (4 * n + 3) + 1 by omega]
      simp [OMA.P_oeis_a275916.Q_seq, (show (4 * n + 3) % 4 = 3 by omega),
        (show (4 * n + 3) / 4 = n by omega)]
    rw [hQ]
    unfold OMA.P_oeis_a275916.q4
    have hlt := OMA.P_oeis_a275916.X_seq_lt_Y_rec (show 1 ≤ n + 1 by omega)
    omega
