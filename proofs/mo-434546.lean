import OMAStatements.S_mo_434546

open OMA.S_mo_434546

namespace OMA.P_mo_434546

theorem pos_length (x : ℕ → ℕ) (n : ℕ) : (pos x n).length = n := by
  simp [pos]

theorem pos_eq_iff {x y : ℕ → ℕ} {n : ℕ} : pos x n = pos y n ↔ ∀ t < n, x t = y t := by
  unfold pos
  rw [List.ofFn_inj]
  constructor
  · intro h t ht
    exact congrFun h ⟨t, ht⟩
  · intro h
    funext i
    exact h i i.2

theorem pos_succ (x : ℕ → ℕ) (n : ℕ) : pos x (n + 1) = pos x n ++ [x n] := by
  unfold pos
  rw [List.ofFn_succ']
  simp

theorem pos_take (x : ℕ → ℕ) {j n : ℕ} (h : j ≤ n) : (pos x n).take j = pos x j := by
  apply List.ext_getElem
  · simp [pos_length, h]
  · intro i h1 h2
    simp [pos]

section

variable (T : Set ℕ) (B : Set (ℕ → ℕ))

/-- The opponent (moving at times in `T`) has a winning strategy (winning means landing in
`B`) from position `p`. -/
def Win (p : List ℕ) : Prop :=
  ∃ σ : List ℕ → ℕ, ∀ x : ℕ → ℕ, pos x p.length = p →
    (∀ t, p.length ≤ t → t ∈ T → x t = σ (pos x t)) → x ∈ B

theorem good_succ {p : List ℕ} (hp : ¬ Win T B p) (hT : p.length ∈ T) (a : ℕ) :
    ¬ Win T B (p ++ [a]) := by
  classical
  rintro ⟨σ', hσ'⟩
  apply hp
  refine ⟨fun q => if q = p then a else σ' q, fun x hx hf => ?_⟩
  have hxa : x p.length = a := by
    have := hf p.length le_rfl hT
    rw [hx] at this
    simpa using this
  apply hσ' x
  · simp only [List.length_append, List.length_singleton]
    rw [pos_succ, hx, hxa]
  · intro t ht hTt
    simp only [List.length_append, List.length_singleton] at ht
    have hne : pos x t ≠ p := by
      intro h
      have := congrArg List.length h
      rw [pos_length] at this
      omega
    have h1 := hf t (by omega) hTt
    simpa [hne] using h1

noncomputable def W (r : List ℕ) : List ℕ → ℕ := by
  classical
  exact if h : Win T B r then h.choose else fun _ => 0

theorem W_spec (r : List ℕ) (hr : Win T B r) : ∀ x : ℕ → ℕ, pos x r.length = r →
    (∀ t, r.length ≤ t → t ∈ T → x t = W T B r (pos x t)) → x ∈ B := by
  unfold W
  rw [dif_pos hr]
  exact hr.choose_spec

noncomputable def σs (ρ : List ℕ) (σ : List ℕ → ℕ) (q : List ℕ) : ℕ := by
  classical
  exact if h : ∃ j, ρ.length ≤ j ∧ j ≤ q.length ∧ Win T B (q.take j) then
    W T B (q.take (Nat.find h)) q else σ q

theorem key {ρ : List ℕ} (hρ : ¬ Win T B ρ) (σ : List ℕ → ℕ) :
    ∃ X : ℕ → ℕ, pos X ρ.length = ρ ∧ (∀ t, ρ.length ≤ t → t ∈ T → X t = σ (pos X t)) ∧
      (∀ n, ρ.length ≤ n → ¬ Win T B (pos X n)) ∧ X ∉ B := by
  classical
  by_contra hcon
  push Not at hcon
  apply hρ
  refine ⟨σs T B ρ σ, fun x hx hf => ?_⟩
  by_cases hbad : ∃ n, ρ.length ≤ n ∧ Win T B (pos x n)
  · have hn0 : ρ.length ≤ Nat.find hbad ∧ Win T B (pos x (Nat.find hbad)) := Nat.find_spec hbad
    apply W_spec T B (pos x (Nat.find hbad)) hn0.2 x (by rw [pos_length])
    intro t ht hTt
    rw [pos_length] at ht
    have h1 := hf t (le_trans hn0.1 ht) hTt
    have hex : ∃ j, ρ.length ≤ j ∧ j ≤ (pos x t).length ∧ Win T B ((pos x t).take j) :=
      ⟨Nat.find hbad, hn0.1, by rw [pos_length]; exact ht, by rw [pos_take x ht]; exact hn0.2⟩
    have hfind : Nat.find hex = Nat.find hbad := by
      apply le_antisymm
      · exact Nat.find_min' hex
          ⟨hn0.1, by rw [pos_length]; exact ht, by rw [pos_take x ht]; exact hn0.2⟩
      · obtain ⟨h1', h2', h3'⟩ := Nat.find_spec hex
        have h2'' : Nat.find hex ≤ t := h2'.trans_eq (pos_length x t)
        rw [pos_take x h2''] at h3'
        exact Nat.find_min' hbad ⟨h1', h3'⟩
    unfold σs at h1
    rw [dif_pos hex, hfind, pos_take x ht] at h1
    exact h1
  · push Not at hbad
    apply hcon x hx _ hbad
    intro t ht hTt
    have h1 := hf t ht hTt
    have hnex : ¬ ∃ j, ρ.length ≤ j ∧ j ≤ (pos x t).length ∧ Win T B ((pos x t).take j) := by
      rintro ⟨j, h1', h2', h3'⟩
      rw [pos_length] at h2'
      rw [pos_take x h2'] at h3'
      exact hbad j h1' h3'
    unfold σs at h1
    rw [dif_neg hnex] at h1
    exact h1

variable (S : ℕ → (List ℕ → ℕ))

noncomputable def Xf (i : ℕ) (ρ : List ℕ) : ℕ → ℕ := by
  classical
  exact if h : ¬ Win T B ρ then (key T B h (S i)).choose else fun _ => 0

theorem Xf_spec (i : ℕ) {ρ : List ℕ} (h : ¬ Win T B ρ) :
    pos (Xf T B S i ρ) ρ.length = ρ ∧
      (∀ t, ρ.length ≤ t → t ∈ T → Xf T B S i ρ t = S i (pos (Xf T B S i ρ) t)) ∧
      (∀ n, ρ.length ≤ n → ¬ Win T B (pos (Xf T B S i ρ) n)) ∧ Xf T B S i ρ ∉ B := by
  unfold Xf
  rw [dif_pos h]
  exact (key T B h (S i)).choose_spec

def Cons (x : ℕ → ℕ) (i n : ℕ) : Prop := ∀ t < n, t ∈ T → x t = S i (pos x t)

noncomputable def g (x : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, Cons T S x i n then Nat.find h else 0

theorem g_eq_of_iff {x y : ℕ → ℕ} {n n' : ℕ} (hc : ∀ i, Cons T S x i n ↔ Cons T S y i n') :
    g T S x n = g T S y n' := by
  classical
  unfold g
  by_cases h : ∃ i, Cons T S x i n
  · have h' : ∃ i, Cons T S y i n' := by
      obtain ⟨i, hi⟩ := h
      exact ⟨i, (hc i).1 hi⟩
    rw [dif_pos h, dif_pos h']
    apply le_antisymm
    · exact Nat.find_min' h ((hc _).2 (Nat.find_spec h'))
    · exact Nat.find_min' h' ((hc _).1 (Nat.find_spec h))
  · have h' : ¬ ∃ i, Cons T S y i n' := by
      rintro ⟨i, hi⟩
      exact h ⟨i, (hc i).2 hi⟩
    rw [dif_neg h, dif_neg h']

theorem g_congr {x y : ℕ → ℕ} {n : ℕ} (hxy : ∀ t < n, x t = y t) : g T S x n = g T S y n := by
  apply g_eq_of_iff
  intro i
  have hp : ∀ t < n, pos x t = pos y t := fun t ht =>
    pos_eq_iff.2 fun s hs => hxy s (by omega)
  constructor
  · intro h t ht hT
    rw [← hxy t ht, ← hp t ht]
    exact h t ht hT
  · intro h t ht hT
    rw [hxy t ht, hp t ht]
    exact h t ht hT

noncomputable def st (x : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (g T S x 0, 0)
  | n + 1 => if g T S x (n + 1) = (st x n).1 then st x n else (g T S x (n + 1), n + 1)

theorem st_congr {x y : ℕ → ℕ} : ∀ {n : ℕ}, (∀ t < n, x t = y t) → st T S x n = st T S y n
  | 0, _ => by
    simp only [st]
    rw [g_congr T S (x := x) (y := y) (n := 0) (fun t ht => absurd ht (Nat.not_lt_zero t))]
  | n + 1, h => by
    have ih := st_congr (n := n) (fun t ht => h t (by omega))
    have hg := g_congr T S h
    simp only [st, ih, hg]

theorem st_fst (x : ℕ → ℕ) : ∀ n, (st T S x n).1 = g T S x n
  | 0 => rfl
  | n + 1 => by
    simp only [st]
    split_ifs with h
    · exact h.symm
    · rfl

theorem st_le (x : ℕ → ℕ) : ∀ n, (st T S x n).2 ≤ n
  | 0 => le_rfl
  | n + 1 => by
    simp only [st]
    split_ifs
    · exact le_trans (st_le x n) (Nat.le_succ n)
    · exact le_rfl

def ext (q : List ℕ) : ℕ → ℕ := fun t => q.getD t 0

theorem ext_pos (x : ℕ → ℕ) (n : ℕ) : ∀ t < n, ext (pos x n) t = x t := by
  intro t ht
  unfold ext
  rw [List.getD_eq_getElem _ _ (by rw [pos_length]; exact ht)]
  simp [pos]

noncomputable def τs (q : List ℕ) : ℕ :=
  Xf T B S (st T S (ext q) q.length).1 (pos (ext q) (st T S (ext q) q.length).2) q.length

theorem τs_pos (x : ℕ → ℕ) (n : ℕ) :
    τs T B S (pos x n) = Xf T B S (st T S x n).1 (pos x (st T S x n).2) n := by
  unfold τs
  rw [pos_length]
  have h1 : st T S (ext (pos x n)) n = st T S x n := st_congr T S (ext_pos x n)
  rw [h1]
  have h2 : pos (ext (pos x n)) (st T S x n).2 = pos x (st T S x n).2 :=
    pos_eq_iff.2 fun t ht => ext_pos x n t (lt_of_lt_of_le ht (st_le T S x n))
  rw [h2]

theorem stabilize (f : ℕ → ℕ) (m : ℕ) (hmono : ∀ n, f n ≤ f (n + 1)) (hb : ∀ n, f n ≤ m) :
    ∃ N, ∀ n, N ≤ n → f n = f N := by
  have hm : Monotone f := monotone_nat_of_le_succ hmono
  by_contra hcon
  push Not at hcon
  have : ∀ k, ∃ n, k ≤ f n := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨n', hn', hne⟩ := hcon n
      have := hm hn'
      exact ⟨n', by omega⟩
  obtain ⟨n, hn⟩ := this (m + 1)
  have := hb n
  omega

theorem general (h0 : ¬ Win T B []) : ∀ m (x : ℕ → ℕ), (∀ t, t ∈ T → x t = S m (pos x t)) →
    (∀ t, t ∉ T → x t = τs T B S (pos x t)) → x ∉ B := by
  classical
  intro m x hO hme
  have hcons : ∀ n, Cons T S x m n := fun n t _ hT => hO t hT
  have hex : ∀ n, ∃ i, Cons T S x i n := fun n => ⟨m, hcons n⟩
  have hg_def : ∀ n, g T S x n = Nat.find (hex n) := by
    intro n
    unfold g
    rw [dif_pos (hex n)]
  have hg_spec : ∀ n, Cons T S x (g T S x n) n := by
    intro n
    rw [hg_def]
    exact Nat.find_spec (hex n)
  have hg_le : ∀ n, g T S x n ≤ m := by
    intro n
    rw [hg_def]
    exact Nat.find_min' _ (hcons n)
  have hg_mono : ∀ n, g T S x n ≤ g T S x (n + 1) := by
    intro n
    rw [hg_def n]
    exact Nat.find_min' _ (fun t ht hT => hg_spec (n + 1) t (by omega) hT)
  -- invariant
  have inv : ∀ n, ¬ Win T B (pos x (st T S x n).2) ∧
      ∀ t < n, x t = Xf T B S (st T S x n).1 (pos x (st T S x n).2) t := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
      simp only [st]
      have : pos x 0 = [] := by simp [pos]
      rw [this]
      exact h0
    | succ n ih =>
      obtain ⟨hgood, hagree⟩ := ih
      have hj := st_le T S x n
      obtain ⟨hXext, hXfol, hXgood, -⟩ := Xf_spec T B S (st T S x n).1 hgood
      rw [pos_length] at hXext hXfol hXgood
      have hposeq : pos x n =
          pos (Xf T B S (st T S x n).1 (pos x (st T S x n).2)) n :=
        pos_eq_iff.2 hagree
      by_cases hc : g T S x (n + 1) = (st T S x n).1
      · have hst : st T S x (n + 1) = st T S x n := by
          simp only [st, hc, if_true]
        rw [hst]
        refine ⟨hgood, fun t ht => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
        · exact hagree t ht
        · subst ht
          by_cases hT : t ∈ T
          · have h1 := hg_spec (t + 1) t (Nat.lt_succ_self t) hT
            rw [hc] at h1
            rw [h1, hXfol t hj hT, ← hposeq]
          · rw [hme t hT, τs_pos]
      · have hst : st T S x (n + 1) = (g T S x (n + 1), n + 1) := by
          simp only [st, hc, if_false]
        have hT : n ∈ T := by
          by_contra hT
          apply hc
          rw [st_fst]
          apply g_eq_of_iff
          intro i
          constructor
          · intro h t ht hTt
            exact h t (by omega) hTt
          · intro h t ht hTt
            rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
            · exact h t ht hTt
            · subst ht
              exact absurd hTt hT
        have hgood' : ¬ Win T B (pos x (n + 1)) := by
          rw [pos_succ]
          apply good_succ T B _ (by rw [pos_length]; exact hT)
          rw [hposeq]
          exact hXgood n hj
        rw [hst]
        refine ⟨hgood', fun t ht => ?_⟩
        obtain ⟨hYext, -, -, -⟩ := Xf_spec T B S (g T S x (n + 1)) hgood'
        rw [pos_length] at hYext
        exact (pos_eq_iff.1 hYext.symm) t ht
  obtain ⟨N, hN⟩ := stabilize (g T S x) m hg_mono hg_le
  have hstN : ∀ n, N ≤ n → st T S x n = st T S x N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hc : g T S x (n + 1) = (st T S x n).1 := by
        rw [st_fst, hN n hn, hN (n + 1) (by omega)]
      simp only [st, hc, if_true]
      exact ih
  have hx : x = Xf T B S (st T S x N).1 (pos x (st T S x N).2) := by
    funext t
    have h1 := (inv (max N (t + 1))).2 t (by omega)
    rw [hstN _ (le_max_left _ _)] at h1
    exact h1
  rw [hx]
  exact (Xf_spec T B S (st T S x N).1 (inv N).1).2.2.2

end

end OMA.P_mo_434546

open OMA.P_mo_434546

theorem OMA.solution : type_of% @OMA.S_mo_434546.main := by
  intro A h1 h2
  constructor
  · intro S hS
    rcases S.eq_empty_or_nonempty with hE | hne
    · exact ⟨fun _ => 0, fun σ hσ => by rw [hE] at hσ; exact absurd hσ (Set.notMem_empty σ)⟩
    obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
    have h0 : ¬ Win {n | Even n} A [] := by
      rintro ⟨σ, hσ⟩
      exact h1 ⟨σ, fun x hx => hσ x (by simp [pos]) fun t _ ht => hx t ht⟩
    refine ⟨τs {n | Even n} A f, ?_⟩
    rintro σ ⟨m, rfl⟩ x hI hII
    exact general {n | Even n} A f h0 m x (fun t ht => hI t ht)
      (fun t ht => hII t (Nat.not_even_iff_odd.1 ht))
  · intro S hS
    rcases S.eq_empty_or_nonempty with hE | hne
    · exact ⟨fun _ => 0, fun σ hσ => by rw [hE] at hσ; exact absurd hσ (Set.notMem_empty σ)⟩
    obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
    have h0 : ¬ Win {n | Odd n} Aᶜ [] := by
      rintro ⟨τ, hτ⟩
      exact h2 ⟨τ, fun x hx => hτ x (by simp [pos]) fun t _ ht => hx t ht⟩
    refine ⟨τs {n | Odd n} Aᶜ f, ?_⟩
    rintro τ ⟨m, rfl⟩ x hI hII
    have := general {n | Odd n} Aᶜ f h0 m x (fun t ht => hII t ht)
      (fun t ht => hI t (Nat.not_odd_iff_even.1 ht))
    simpa using this
