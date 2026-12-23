import OMAReductions.R_opg_behzads_conjecture_R2_H1_R2
import Mathlib

/-! Proof of opg-behzads-conjecture.R2.H1.R2.H1.
Combines Rosenfeld-Vijayaditya (Δ = 3, @koolkao) and Kostochka (Δ = 4 and Δ = 5 multigraph reduction, @sobrien032). -/


namespace SimpleGraph
variable {V : Type*} (G : SimpleGraph V)
def IsTotalColoring {ι : Type*} (c : V ⊕ G.edgeSet → ι) : Prop :=
  (∀ u v, G.Adj u v → c (Sum.inl u) ≠ c (Sum.inl v)) ∧
  (∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) →
    c (Sum.inr e) ≠ c (Sum.inr f)) ∧
  (∀ (v : V) (e : G.edgeSet), v ∈ (e : Sym2 V) → c (Sum.inl v) ≠ c (Sum.inr e))
def TotalColorable (n : ℕ) : Prop :=
  ∃ c : V ⊕ G.edgeSet → Fin n, G.IsTotalColoring c
noncomputable def totalChromaticNumber : ℕ :=
  sInf {n | G.TotalColorable n}
theorem isTotalColoring_of_injective {ι : Type*} {c : V ⊕ G.edgeSet → ι}
    (hc : Function.Injective c) : G.IsTotalColoring c :=
  ⟨fun _ _ huv h => G.ne_of_adj huv (Sum.inl_injective (hc h)),
    fun _ _ hef _ h => hef (Sum.inr_injective (hc h)),
    fun _ _ _ h => Sum.inl_ne_inr (hc h)⟩
theorem totalColorable_card_add_card [Fintype V] [DecidableRel G.Adj] :
    G.TotalColorable (Fintype.card V + Fintype.card G.edgeSet) :=
  ⟨fun x => (Fintype.equivFin (V ⊕ G.edgeSet) x).cast (Fintype.card_sum ..),
    G.isTotalColoring_of_injective fun _ _ h =>
      (Fintype.equivFin _).injective (Fin.cast_injective _ h)⟩
end SimpleGraph

namespace OMA.TotalC3
open SimpleGraph
def l1_pick (u v w : ℕ) : ℕ :=
  if 0 ≠ u ∧ 0 ≠ v ∧ 0 ≠ w then 0
  else if 1 ≠ u ∧ 1 ≠ v ∧ 1 ≠ w then 1
  else if 2 ≠ u ∧ 2 ≠ v ∧ 2 ≠ w then 2 else 3
lemma l1_pick_spec (u v w : ℕ) :
    l1_pick u v w < 4 ∧ l1_pick u v w ≠ u ∧ l1_pick u v w ≠ v ∧ l1_pick u v w ≠ w := by
  unfold l1_pick
  split_ifs <;> omega
lemma l1_per {k : ℕ} {a : ℕ → ℕ} (ha : ∀ i, a (i + k) = a i) (n i : ℕ) :
    a (i + k * n) = a i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, ha, ih]
lemma l1_mod {k : ℕ} {a : ℕ → ℕ} (ha : ∀ i, a (i + k) = a i) (i j : ℕ) :
    a (i + j) = a (i % k + j) := by
  have h := Nat.mod_add_div i k
  rw [← l1_per ha (i / k) (i % k + j)]
  congr 1
  omega
lemma l1_succ_mod {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    (i % k = k - 1 ∧ (i + 1) % k = 0) ∨ (i % k < k - 1 ∧ (i + 1) % k = i % k + 1) := by
  have hlt := Nat.mod_lt i (by omega : 0 < k)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
  rcases Nat.lt_or_ge (i % k + 1) k with h | h
  · right; exact ⟨by omega, Nat.mod_eq_of_lt h⟩
  · left; refine ⟨by omega, ?_⟩
    rw [show i % k + 1 = k by omega, Nat.mod_self]
lemma l1_three (k : ℕ) (hk : 2 ≤ k) (P : ℕ → Prop) (c1 c2 c3 : ℕ)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3) (p1 : P c1) (p2 : P c2) (p3 : P c3) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧ ∀ i, P (f i) ∧ f i ≠ f (i + 1) := by
  refine ⟨fun i => if i % k = k - 1 then c3 else if i % k % 2 = 0 then c1 else c2, ?_, ?_⟩
  · intro i; simp only [Nat.add_mod_right]
  · intro i
    refine ⟨by dsimp only; split_ifs <;> assumption, ?_⟩
    dsimp only
    rcases l1_succ_mod hk i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; split_ifs <;> omega
    · rw [h2]; split_ifs <;> omega
lemma l1_two (k : ℕ) (hk : k % 2 = 0) (P : ℕ → Prop) (c1 c2 : ℕ) (h12 : c1 ≠ c2)
    (p1 : P c1) (p2 : P c2) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧ ∀ i, P (f i) ∧ f i ≠ f (i + 1) := by
  refine ⟨fun i => if i % 2 = 0 then c1 else c2, ?_, ?_⟩
  · intro i; dsimp only
    rw [show (i + k) % 2 = i % 2 by omega]
  · intro i
    refine ⟨by dsimp only; split_ifs <;> assumption, ?_⟩
    dsimp only; split_ifs <;> omega
def l1_g (a : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | j + 1 => l1_pick (a (j + 1)) (a (j + 2)) (l1_g a x j)
lemma l1_caseA0 (k : ℕ) (hk : 2 ≤ k) (a : ℕ → ℕ) (ha : ∀ i, a (i + k) = a i)
    (hx : a (k - 1) < 4 ∧ a (k - 1) ≠ a 0 ∧ a (k - 1) ≠ a 1) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧
      ∀ i, f i < 4 ∧ f i ≠ a i ∧ f i ≠ a (i + 1) ∧ f i ≠ f (i + 1) := by
  have hg : ∀ j, l1_g a (a (k - 1)) j < 4 ∧ l1_g a (a (k - 1)) j ≠ a j ∧
      l1_g a (a (k - 1)) j ≠ a (j + 1) := by
    intro j
    cases j with
    | zero => exact hx
    | succ j =>
      have := l1_pick_spec (a (j + 1)) (a (j + 2)) (l1_g a (a (k - 1)) j)
      exact ⟨this.1, this.2.1, this.2.2.1⟩
  refine ⟨fun i => l1_g a (a (k - 1)) (i % k), ?_, ?_⟩
  · intro i; simp only [Nat.add_mod_right]
  · intro i
    dsimp only
    have e0 : a i = a (i % k) := by simpa using l1_mod ha i 0
    have e1 := l1_mod ha i 1
    obtain ⟨g1, g2, g3⟩ := hg (i % k)
    refine ⟨g1, by rw [e0]; exact g2, by rw [e1]; exact g3, ?_⟩
    rcases l1_succ_mod hk i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, h1]; rw [h1] at g2; exact g2
    · rw [h2]; exact (l1_pick_spec _ _ (l1_g a (a (k - 1)) (i % k))).2.2.2.symm
lemma l1_caseA (k : ℕ) (hk : 2 ≤ k) (a : ℕ → ℕ) (ha : ∀ i, a (i + k) = a i) (s : ℕ)
    (hx : a (s + k - 1) < 4 ∧ a (s + k - 1) ≠ a s ∧ a (s + k - 1) ≠ a (s + 1)) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧
      ∀ i, f i < 4 ∧ f i ≠ a i ∧ f i ≠ a (i + 1) ∧ f i ≠ f (i + 1) := by
  obtain ⟨f, hf1, hf2⟩ := l1_caseA0 k hk (fun j => a (j + s))
    (fun i => by rw [show i + k + s = i + s + k by omega, ha])
    (by rw [show k - 1 + s = s + k - 1 by omega, Nat.zero_add,
      show 1 + s = s + 1 by omega]; exact hx)
  have hts : ∀ i, i + (k - s % k) + s = i + k * (s / k + 1) := by
    intro i
    have h := Nat.mod_add_div s k
    have := Nat.mod_lt s (by omega : 0 < k)
    rw [Nat.mul_add, Nat.mul_one]; omega
  refine ⟨fun i => f (i + (k - s % k)), ?_, ?_⟩
  · intro i; dsimp only
    rw [show i + k + (k - s % k) = i + (k - s % k) + k by omega, hf1]
  · intro i; simp only
    obtain ⟨h1, h2, h3, h4⟩ := hf2 (i + (k - s % k))
    rw [hts, l1_per ha] at h2
    rw [show i + (k - s % k) + 1 + s = (i + 1) + k * (s / k + 1) by rw [← hts]; omega,
      l1_per ha] at h3
    rw [show i + 1 + (k - s % k) = i + (k - s % k) + 1 by omega]
    exact ⟨h1, h2, h3, h4⟩
def l1_P (a : ℕ → ℕ) (i c : ℕ) : Prop := c < 4 ∧ c ≠ a i ∧ c ≠ a (i + 1)
lemma l1_caseB (k : ℕ) (hk : 3 ≤ k) (a : ℕ → ℕ) (ha : ∀ i, a (i + k) = a i)
    (hB : ∀ i, a i < 4 → a i ≠ a (i + 1) → a i = a (i + 2)) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧
      ∀ i, f i < 4 ∧ f i ≠ a i ∧ f i ≠ a (i + 1) ∧ f i ≠ f (i + 1) := by
  have step : ∀ m i c, l1_P a (i + m) c → l1_P a i c := by
    intro m
    induction m with
    | zero => intro i c h; exact h
    | succ m ih =>
      intro i c h
      have h' := ih (i + 1) c (by rw [show i + 1 + m = i + (m + 1) by omega]; exact h)
      have := hB i
      unfold l1_P at h' ⊢
      rw [show i + 1 + 1 = i + 2 by omega] at h'
      omega
  have up : ∀ c, l1_P a 0 c → ∀ i, l1_P a i c := by
    intro c h i
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show i ≤ k * (i + 1) by nlinarith)
    apply step m i c
    rw [← hm]
    have e0 : a (k * (i + 1)) = a 0 := by simpa using l1_per ha (i + 1) 0
    have e1 : a (k * (i + 1) + 1) = a 1 := by rw [Nat.add_comm]; exact l1_per ha (i + 1) 1
    unfold l1_P at h ⊢
    rw [e0, e1]; exact h
  have fin : ∀ f : ℕ → ℕ, (∀ i, f (i + k) = f i) →
      (∀ i, (∀ j, l1_P a j (f i)) ∧ f i ≠ f (i + 1)) →
      ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧
        ∀ i, f i < 4 ∧ f i ≠ a i ∧ f i ≠ a (i + 1) ∧ f i ≠ f (i + 1) := by
    intro f hf hf2
    refine ⟨f, hf, fun i => ?_⟩
    obtain ⟨hp, hne⟩ := hf2 i
    obtain ⟨x1, x2, x3⟩ := hp i
    exact ⟨x1, x2, x3, hne⟩
  obtain ⟨p1, p11, p12, p13⟩ := l1_pick_spec (a 0) (a 1) (a 0)
  obtain ⟨p2, p21, p22, p23⟩ := l1_pick_spec (a 0) (a 1) (l1_pick (a 0) (a 1) (a 0))
  have q1 : l1_P a 0 (l1_pick (a 0) (a 1) (a 0)) := ⟨p1, p11, p12⟩
  have q2 : l1_P a 0 (l1_pick (a 0) (a 1) (l1_pick (a 0) (a 1) (a 0))) := ⟨p2, p21, p22⟩
  by_cases hpar : k % 2 = 0
  · obtain ⟨f, hf, hf2⟩ := l1_two k hpar (fun c => ∀ j, l1_P a j c) _ _ (Ne.symm p23)
      (up _ q1) (up _ q2)
    exact fin f hf hf2
  by_cases h3 : ∃ c3, l1_P a 0 c3 ∧ c3 ≠ l1_pick (a 0) (a 1) (a 0) ∧
      c3 ≠ l1_pick (a 0) (a 1) (l1_pick (a 0) (a 1) (a 0))
  · obtain ⟨c3, hc3, n1, n2⟩ := h3
    obtain ⟨f, hf, hf2⟩ := l1_three k (by omega) (fun c => ∀ j, l1_P a j c) _ _ _
      (Ne.symm p23) (Ne.symm n1) (Ne.symm n2) (up _ q1) (up _ q2) (up _ hc3)
    exact fin f hf hf2
  exfalso
  have hno : ∀ c, l1_P a 0 c → c = l1_pick (a 0) (a 1) (a 0) ∨
      c = l1_pick (a 0) (a 1) (l1_pick (a 0) (a 1) (a 0)) := fun c hc => by
    by_contra hh
    exact h3 ⟨c, hc, fun e => hh (Or.inl e), fun e => hh (Or.inr e)⟩
  have hne : a 0 < 4 ∧ a 1 < 4 ∧ a 0 ≠ a 1 := by
    have t0 := hno 0
    have t1 := hno 1
    have t2 := hno 2
    have t3 := hno 3
    unfold l1_P at t0 t1 t2 t3
    simp only [imp_iff_not_or, not_and_or, not_not, Nat.zero_add] at t0 t1 t2 t3
    omega
  have hn : ∀ i, ¬ l1_P a i (a 0) ∧ ¬ l1_P a i (a 1) := fun i =>
    ⟨fun h => (step i 0 _ (by rwa [Nat.zero_add])).2.1 rfl,
     fun h => (step i 0 _ (by rwa [Nat.zero_add])).2.2 rfl⟩
  have h2 : ∀ i, a (i + 2) = a i := by
    intro i
    have u := hn i
    have v := hn (i + 1)
    unfold l1_P at u v
    rw [show i + 1 + 1 = i + 2 by omega] at v
    omega
  have hev : ∀ j, a (2 * j) = a 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ, h2, ih]
  have e := ha 1
  rw [show 1 + k = 2 * ((k + 1) / 2) by omega, hev] at e
  exact hne.2.2 e
theorem cyc_col (q k : ℕ) (hq3 : 3 ≤ q) (hq4 : q ≤ 4) (hk : 3 ≤ k) (a : ℕ → ℕ)
    (ha : ∀ i, a (i + k) = a i) (h3 : q = 3 → ∀ i, q ≤ a i) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧
      ∀ i, f i < q ∧ f i ≠ a i ∧ f i ≠ a (i + 1) ∧ f i ≠ f (i + 1) := by
  rcases (show q = 3 ∨ q = 4 by omega) with rfl | rfl
  · obtain ⟨f, hf, hf2⟩ := l1_three k (by omega) (fun c => c < 3) 0 1 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨f, hf, fun i => ?_⟩
    have u1 := h3 rfl i
    have u2 := h3 rfl (i + 1)
    obtain ⟨h4, h5⟩ := hf2 i
    exact ⟨h4, by omega, by omega, h5⟩
  · by_cases hA : ∃ s, a (s + k - 1) < 4 ∧ a (s + k - 1) ≠ a s ∧ a (s + k - 1) ≠ a (s + 1)
    · obtain ⟨s, hs⟩ := hA
      exact l1_caseA k (by omega) a ha s hs
    · apply l1_caseB k hk a ha
      intro i u1 u2
      by_contra u4
      apply hA
      refine ⟨i + 1, ?_⟩
      rw [show i + 1 + k - 1 = i + k by omega, ha, show i + 1 + 1 = i + 2 by omega]
      exact ⟨u1, u2, u4⟩
lemma lc_succ_mod {k r : ℕ} (hk : 2 ≤ k) (i : ℕ) (hr : i % k = r) :
    (i + 1) % k = if r + 1 = k then 0 else r + 1 := by
  have h1 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
  have hlt : r < k := hr ▸ Nat.mod_lt _ (by omega)
  rw [Nat.add_mod, hr, h1]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)
lemma lc_cycle {V : Type} (H : SimpleGraph V) (l : List V) (hnd : l.Nodup)
    (hc : l.IsChain H.Adj) (j : ℕ) (hj2 : 2 ≤ j) (hjl : j < l.length)
    (hadj : H.Adj l[j] l[0]) :
    ∃ (k : ℕ) (z : ℕ → V), 3 ≤ k ∧ (∀ i, z (i + k) = z i) ∧
      (∀ i j, i < k → j < k → z i = z j → i = j) ∧ ∀ i, H.Adj (z i) (z (i + 1)) := by
  have hl0 : 0 < l.length := by omega
  refine ⟨j + 1, fun i => l.getD (i % (j + 1)) l[0], by omega, ?_, ?_, ?_⟩
  · intro i
    simp only [Nat.add_mod_right]
  · intro a b ha hb hab
    simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hab
    exact (hnd.getElem_inj_iff).1 hab
  · intro i
    have hr : i % (j + 1) < j + 1 := Nat.mod_lt _ (by omega)
    have hs := lc_succ_mod (k := j + 1) (by omega) i rfl
    simp only
    rw [hs]
    split_ifs with h
    · have hij : i % (j + 1) = j := by omega
      rw [hij, List.getD_eq_getElem _ _ hjl, List.getD_eq_getElem _ _ hl0]
      exact hadj
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact hc.getElem _ (by omega)
theorem leaf_or_cycle {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) {u v : V}
    (huv : H.Adj u v) :
    (∃ l x : V, H.Adj l x ∧ ∀ y, H.Adj l y → y = x) ∨
    (∃ (k : ℕ) (z : ℕ → V), 3 ≤ k ∧ (∀ i, z (i + k) = z i) ∧
      (∀ i j, i < k → j < k → z i = z j → i = j) ∧ ∀ i, H.Adj (z i) (z (i + 1))) := by
  classical
  let P : ℕ → Prop := fun m => ∃ l : List V, l.Nodup ∧ l.IsChain H.Adj ∧ l.length = m
  let n := Fintype.card V
  have h2 : P 2 := ⟨[u, v], by simp [H.ne_of_adj huv], by simp [huv], rfl⟩
  have h2n : 2 ≤ n := by
    have := List.Nodup.length_le_card (show [u, v].Nodup by simp [H.ne_of_adj huv])
    simpa using this
  have hN : 2 ≤ Nat.findGreatest P n := Nat.le_findGreatest h2n h2
  obtain ⟨l, hnd, hc, hlen⟩ := Nat.findGreatest_spec (P := P) h2n h2
  match l, hnd, hc, hlen with
  | a :: b :: t, hnd, hc, hlen =>
    have hmem : ∀ y, H.Adj a y → y ∈ a :: b :: t := by
      intro y hy
      by_contra hy'
      have hnd' : (y :: a :: b :: t).Nodup := List.nodup_cons.2 ⟨hy', hnd⟩
      have hle := hnd'.length_le_card
      have hP : P (Nat.findGreatest P n + 1) :=
        ⟨y :: a :: b :: t, hnd', List.IsChain.cons_cons hy.symm hc, by simp [← hlen]⟩
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (by rw [← hlen]; simpa [n] using hle) hP
    by_cases hcyc : ∃ j, ∃ hj : j < (a :: b :: t).length, 2 ≤ j ∧
        H.Adj (a :: b :: t)[j] a
    · obtain ⟨j, hj, hj2, hadj⟩ := hcyc
      exact Or.inr (lc_cycle H _ hnd hc j hj2 hj hadj)
    · refine Or.inl ⟨a, b, List.rel_of_isChain_cons_cons hc, fun y hy => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hmem y hy)
      match j, hj with
      | 0, _ => exact absurd hy (by simp)
      | 1, _ => rfl
      | j + 2, hj => exact absurd ⟨j + 2, hj, by omega, hy.symm⟩ hcyc
  | [], _, _, hlen => simp at hlen; omega
  | [_], _, _, hlen => simp at hlen; omega
section edge
variable {V : Type} [Fintype V] [DecidableEq V]
open Classical in
noncomputable def dg (H : SimpleGraph V) (z : V) : ℕ := (Finset.univ.filter (H.Adj z)).card
open Classical in
noncomputable def em (H : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2)).card
def ind (b q : ℕ) : ℕ := if b < q then 1 else 0
lemma ind_le (b q : ℕ) : ind b q ≤ 1 := by unfold ind; split_ifs <;> omega
def GoodE (H : SimpleGraph V) (b : V → ℕ) (q : ℕ) (φ : Sym2 V → ℕ) : Prop :=
  (∀ x y, H.Adj x y → φ s(x, y) < q ∧ φ s(x, y) ≠ b x) ∧
  (∀ x y w, H.Adj x y → H.Adj x w → y ≠ w → φ s(x, y) ≠ φ s(x, w))
lemma exists_avoid {q : ℕ} (S : Finset ℕ) (h : (S.filter (· < q)).card < q) :
    ∃ c, c < q ∧ c ∉ S := by
  by_contra hc
  push_neg at hc
  have : Finset.range q ⊆ S.filter (· < q) := by
    intro c hc'
    rw [Finset.mem_range] at hc'
    exact Finset.mem_filter.mpr ⟨hc c hc', hc'⟩
  have := Finset.card_le_card this
  simp at this
  omega
lemma card_pair_filter (a c q : ℕ) :
    (({a, c} : Finset ℕ).filter (· < q)).card ≤ ind a q + ind c q := by
  unfold ind
  by_cases ha : a < q <;> by_cases hc : c < q
  · rw [if_pos ha, if_pos hc]
    exact (Finset.card_filter_le _ _).trans (Finset.card_insert_le _ _)
  · rw [if_pos ha, if_neg hc]
    have : ({a, c} : Finset ℕ).filter (· < q) ⊆ {a} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ⟨rfl | rfl, h⟩
      · simp
      · exact absurd h hc
    exact (Finset.card_le_card this).trans (by simp)
  · rw [if_neg ha, if_pos hc]
    have : ({a, c} : Finset ℕ).filter (· < q) ⊆ {c} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ⟨rfl | rfl, h⟩
      · exact absurd h ha
      · simp
    exact (Finset.card_le_card this).trans (by simp)
  · rw [if_neg ha, if_neg hc]
    have : ({a, c} : Finset ℕ).filter (· < q) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    rw [this]; simp
lemma card_single_filter (a q : ℕ) : (({a} : Finset ℕ).filter (· < q)).card ≤ ind a q := by
  unfold ind
  by_cases ha : a < q
  · rw [if_pos ha]; exact (Finset.card_filter_le _ _).trans (by simp)
  · rw [if_neg ha]
    have : ({a} : Finset ℕ).filter (· < q) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]; rintro rfl; exact ha
    rw [this]; simp
lemma dg_mono {H H' : SimpleGraph V} (h : H' ≤ H) (z : V) : dg H' z ≤ dg H z := by
  classical
  unfold dg
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  convert h hy
lemma em_lt {H H' : SimpleGraph V} (h : H' ≤ H) {x y : V} (hxy : H.Adj x y)
    (hn : ¬ H'.Adj x y) : em H' < em H := by
  classical
  unfold em
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(x, y), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert hxy
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert hn
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    convert h hp
lemma dg_pos {H : SimpleGraph V} {x y : V} (h : H.Adj x y) : 1 ≤ dg H x := by
  classical
  unfold dg
  apply Finset.card_pos.mpr
  exact ⟨y, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert h⟩
lemma dg_erase_two {H H' : SimpleGraph V} (h : H' ≤ H) {z a c : V} (ha : H.Adj z a) (hc : H.Adj z c)
    (hac : a ≠ c) (hna : ¬ H'.Adj z a) (hnc : ¬ H'.Adj z c) : dg H' z + 2 ≤ dg H z := by
  classical
  unfold dg
  have hsub : Finset.univ.filter (H'.Adj z) ⊆ ((Finset.univ.filter (H.Adj z)).erase a).erase c := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hy ⊢
    have hy' : H'.Adj z y := by convert hy
    refine ⟨fun e => hnc (e ▸ hy'), fun e => hna (e ▸ hy'), ?_⟩
    convert h hy'
  have h1 := Finset.card_le_card hsub
  have hmc : c ∈ (Finset.univ.filter (H.Adj z)).erase a := by
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e => hac e.symm, by convert hc⟩
  have hma : a ∈ Finset.univ.filter (H.Adj z) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert ha
  rw [Finset.card_erase_of_mem hmc, Finset.card_erase_of_mem hma] at h1
  have : 2 ≤ (Finset.univ.filter (H.Adj z)).card := by
    have := Finset.card_le_card (show {a, c} ⊆ Finset.univ.filter (H.Adj z) by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hma
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert hc)
    rwa [Finset.card_pair hac] at this
  omega
lemma dg_erase_one {H H' : SimpleGraph V} (h : H' ≤ H) {z a : V} (ha : H.Adj z a)
    (hna : ¬ H'.Adj z a) : dg H' z + 1 ≤ dg H z := by
  classical
  unfold dg
  have hsub : Finset.univ.filter (H'.Adj z) ⊆ (Finset.univ.filter (H.Adj z)).erase a := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hy ⊢
    have hy' : H'.Adj z y := by convert hy
    refine ⟨fun e => hna (e ▸ hy'), ?_⟩
    convert h hy'
  have h1 := Finset.card_le_card hsub
  have hma : a ∈ Finset.univ.filter (H.Adj z) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert ha
  rw [Finset.card_erase_of_mem hma] at h1
  have : 1 ≤ (Finset.univ.filter (H.Adj z)).card := Finset.card_pos.mpr ⟨a, hma⟩
  omega
lemma per_mod {α : Type*} {z : ℕ → α} {k : ℕ} (hper : ∀ i, z (i + k) = z i) (i : ℕ) :
    z i = z (i % k) := by
  have key : ∀ m r, z (r + k * m) = z r := by
    intro m
    induction m with
    | zero => intro r; simp
    | succ m ih => intro r; rw [show r + k * (m + 1) = (r + k * m) + k by ring, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div i k]
  exact key _ _
lemma mod_succ' {i k : ℕ} (hk : 2 ≤ k) :
    (i + 1) % k = if i % k + 1 < k then i % k + 1 else 0 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)]
  have hr := Nat.mod_lt i (show 0 < k by omega)
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i % k + 1 = k by omega, Nat.mod_self]
lemma mod_pred' {p k : ℕ} (hk : 2 ≤ k) (hp : p < k) :
    (p + k - 1) % k = if p = 0 then k - 1 else p - 1 := by
  split_ifs with h
  · subst h; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show p + k - 1 = (p - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
end edge
section lem2
variable {V : Type} [Fintype V] [DecidableEq V]
lemma leaf_step {q : ℕ} {H : SimpleGraph V} {b : V → ℕ}
    (hb : ∀ z, dg H z + ind (b z) q + 1 ≤ q) {l x : V} (hlx : H.Adj l x)
    (hl : ∀ y, H.Adj l y → y = x) {φ' : Sym2 V → ℕ}
    (hφ' : GoodE (H.deleteEdges {s(l, x)}) b q φ') : ∃ φ, GoodE H b q φ := by
  classical
  set H' := H.deleteEdges {s(l, x)} with hH'
  have adj' : ∀ a c, H'.Adj a c ↔ H.Adj a c ∧ s(a, c) ≠ s(l, x) := by
    intro a c; simp [hH', deleteEdges_adj]
  set N := Finset.univ.filter (fun y => H.Adj x y ∧ y ≠ l) with hN
  set S := N.image (fun y => φ' s(x, y)) ∪ {b l, b x} with hS
  have hNc : N.card + 1 ≤ dg H x := by
    have hsub : N ⊆ (Finset.univ.filter (H.Adj x)).erase l := by
      intro y hy
      simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hy.2, hy.1⟩
    have hm : l ∈ Finset.univ.filter (H.Adj x) := by simp [hlx.symm]
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hm] at this
    have h1 : 1 ≤ (Finset.univ.filter (H.Adj x)).card := Finset.card_pos.mpr ⟨l, hm⟩
    have hd : dg H x = (Finset.univ.filter (H.Adj x)).card := rfl
    omega
  have hSc : (S.filter (· < q)).card < q := by
    rw [hS, Finset.filter_union]
    have e1 := Finset.card_union_le ((N.image (fun y => φ' s(x, y))).filter (· < q))
      (({b l, b x} : Finset ℕ).filter (· < q))
    have e2 := (Finset.card_filter_le ((N.image (fun y => φ' s(x, y)))) (· < q)).trans
      (Finset.card_image_le (s := N) (f := fun y => φ' s(x, y)))
    have e3 := card_pair_filter (b l) (b x) q
    have h1 := hb l
    have h2 := hb x
    have hl1 := dg_pos hlx
    have := ind_le (b l) q
    omega
  obtain ⟨c, hcq, hcS⟩ := exists_avoid S hSc
  have cne : ∀ y, H.Adj x y → y ≠ l → c ≠ φ' s(x, y) := by
    intro y hy hyl h
    exact hcS (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, by simp [hN, hy, hyl], h.symm⟩))
  have cbl : c ≠ b l := fun h => hcS (Finset.mem_union_right _ (by simp [h]))
  have cbx : c ≠ b x := fun h => hcS (Finset.mem_union_right _ (by simp [h]))
  refine ⟨fun e => if e = s(l, x) then c else φ' e, ?_, ?_⟩
  · intro a d had
    by_cases he : s(a, d) = s(l, x)
    · simp only [he, if_true]
      refine ⟨hcq, ?_⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact cbl
      · exact cbx
    · simp only [he, if_false]
      exact hφ'.1 a d ((adj' a d).mpr ⟨had, he⟩)
  · intro a d w had haw hdw
    by_cases h1 : s(a, d) = s(l, x) <;> by_cases h2 : s(a, w) = s(l, x)
    · exact absurd (h1.trans h2.symm) (fun h => hdw (Sym2.congr_right.mp h))
    · simp only [h1, h2, if_true, if_false]
      rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (hl w haw) (fun h => hdw h.symm)
      · exact cne w haw (fun h => hdw h.symm)
    · simp only [h1, h2, if_true, if_false]
      rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (hl d had) hdw
      · exact (cne d had hdw).symm
    · simp only [h1, h2, if_false]
      exact hφ'.2 a d w ((adj' a d).mpr ⟨had, h1⟩) ((adj' a w).mpr ⟨haw, h2⟩) hdw
lemma cycle_step {q : ℕ} (hq3 : 3 ≤ q) (hq4 : q ≤ 4) {H : SimpleGraph V} {b : V → ℕ}
    (hb : ∀ z, dg H z + ind (b z) q + 1 ≤ q) {k : ℕ} {z : ℕ → V} (hk : 3 ≤ k)
    (hper : ∀ i, z (i + k) = z i) (hinj : ∀ i j, i < k → j < k → z i = z j → i = j)
    (hadj : ∀ i, H.Adj (z i) (z (i + 1))) {φ' : Sym2 V → ℕ}
    (hφ' : GoodE (H.deleteEdges {e | ∃ i, e = s(z i, z (i + 1))}) b q φ') :
    ∃ φ, GoodE H b q φ := by
  classical
  set CE : Set (Sym2 V) := {e | ∃ i, e = s(z i, z (i + 1))} with hCE
  set H' := H.deleteEdges CE with hH'
  have adj' : ∀ a c, H'.Adj a c ↔ H.Adj a c ∧ s(a, c) ∉ CE := by
    intro a c; simp only [hH', deleteEdges_adj]
  have hk0 : 0 < k := by omega
  have zm : ∀ i, z i = z (i % k) := per_mod hper
  have zeq : ∀ a c, z a = z c → a % k = c % k := by
    intro a c h
    rw [zm a, zm c] at h
    exact hinj _ _ (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0) h
  have zs : ∀ i, z (i + 1) = z (i % k + 1) := by
    intro i
    rw [zm (i + 1), zm (i % k + 1)]
    congr 1
    rw [Nat.add_mod i 1 k, Nat.add_mod (i % k) 1 k, Nat.mod_mod]
  have nb : ∀ p, p < k → ∀ y, s(z p, y) ∈ CE → y = z (p + 1) ∨ y = z (p + k - 1) := by
    intro p hp y hy
    obtain ⟨i, hi⟩ := hy
    rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have := zeq _ _ h1
      rw [Nat.mod_eq_of_lt hp] at this
      rw [h2, zs i, ← this]
    · right
      have := zeq _ _ h1
      rw [Nat.mod_eq_of_lt hp, mod_succ' (by omega)] at this
      have key : i % k = (p + k - 1) % k := by
        rw [mod_pred' (by omega) hp]
        have hr := Nat.mod_lt i hk0
        split_ifs at this ⊢ <;> omega
      rw [h2, zm i, zm (p + k - 1), key]
  have nne : ∀ p, p < k → z (p + 1) ≠ z (p + k - 1) := by
    intro p hp h
    have := zeq _ _ h
    rw [mod_pred' (by omega) hp, mod_succ' (by omega), Nat.mod_eq_of_lt hp] at this
    split_ifs at this <;> omega
  have zk : ∀ p, z (p + k - 1 + 1) = z p := by
    intro p; rw [show p + k - 1 + 1 = p + k by omega, hper]
  have inCE1 : ∀ p, s(z p, z (p + 1)) ∈ CE := fun p => ⟨p, rfl⟩
  have inCE2 : ∀ p, s(z p, z (p + k - 1)) ∈ CE := fun p => ⟨p + k - 1, by rw [zk, Sym2.eq_swap]⟩
  have hle : H' ≤ H := deleteEdges_le _
  set A : V → Finset ℕ := fun w =>
    ((Finset.univ.filter (H'.Adj w)).image (fun y => φ' s(w, y)) ∪ {b w}).filter (· < q) with hA
  have hAc : ∀ i, (A (z i)).card + 3 ≤ q := by
    intro i
    rw [zm i]
    set p := i % k
    have hp : p < k := Nat.mod_lt _ hk0
    have hb2 : H.Adj (z p) (z (p + k - 1)) := by
      have := hadj (p + k - 1); rw [zk] at this; exact this.symm
    have hd := dg_erase_two hle (hadj p) hb2 (nne p hp) (fun h => ((adj' _ _).mp h).2 (inCE1 p)) (fun h => ((adj' _ _).mp h).2 (inCE2 p))
    have e1 : (A (z p)).card ≤ dg H' (z p) + ind (b (z p)) q := by
      simp only [hA, Finset.filter_union]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_single_filter _ _))
      refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
      unfold dg; apply le_of_eq; congr 1; ext; simp
    have := hb (z p)
    omega
  set aa : ℕ → ℕ := fun i => if h : (A (z i)).Nonempty then (A (z i)).min' h else q with haa
  have aa_per : ∀ i, aa (i + k) = aa i := by intro i; simp only [haa, hper]
  have aa_eq : ∀ i, ∀ c ∈ A (z i), c = aa i := by
    intro i c hc
    have hne : (A (z i)).Nonempty := ⟨c, hc⟩
    simp only [haa, dif_pos hne]
    have h1 : (A (z i)).card ≤ 1 := by have := hAc i; omega
    exact Finset.card_le_one.mp h1 _ hc _ (Finset.min'_mem _ _)
  have aa3 : q = 3 → ∀ i, q ≤ aa i := by
    intro h3 i
    have h0 : A (z i) = ∅ := by
      have := hAc i
      exact Finset.card_eq_zero.mp (by omega)
    simp only [haa, h0, Finset.not_nonempty_empty, dif_neg, not_false_eq_true, le_refl]
  obtain ⟨f, fper, hf⟩ := cyc_col q k hq3 hq4 hk aa aa_per aa3
  have fm : ∀ i, f i = f (i % k) := per_mod fper
  let φ : Sym2 V → ℕ := fun e =>
    if h : ∃ i, i < k ∧ e = s(z i, z (i + 1)) then f (Nat.find h) else φ' e
  have φc : ∀ i, φ s(z i, z (i + 1)) = f i := by
    intro i
    have h : ∃ j, j < k ∧ s(z i, z (i + 1)) = s(z j, z (j + 1)) :=
      ⟨i % k, Nat.mod_lt _ hk0, by rw [zm i, zs i, ← zm i]⟩
    simp only [φ, dif_pos h]
    obtain ⟨hj, he⟩ := Nat.find_spec h
    set j := Nat.find h
    rw [fm i]
    congr 1
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := zeq _ _ h1; rw [Nat.mod_eq_of_lt hj] at this; exact this.symm
    · exfalso
      have e1 := zeq _ _ h1
      have e2 := zeq _ _ h2
      rw [mod_succ' (i := j) (show 2 ≤ k by omega), Nat.mod_eq_of_lt hj] at e1
      rw [mod_succ' (i := i) (show 2 ≤ k by omega), Nat.mod_eq_of_lt hj] at e2
      have hr := Nat.mod_lt i hk0
      split_ifs at e1 e2 <;> omega
  have φo : ∀ e, e ∉ CE → φ e = φ' e := by
    intro e he
    have h : ¬ ∃ i, i < k ∧ e = s(z i, z (i + 1)) := fun ⟨i, _, hi⟩ => he ⟨i, hi⟩
    simp only [φ, dif_neg h]
  have onc : ∀ x y, s(x, y) ∈ CE → ∃ p, p < k ∧ x = z p := by
    intro x y ⟨i, hi⟩
    rcases Sym2.eq_iff.mp hi with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨i % k, Nat.mod_lt _ hk0, h1.trans (zm i)⟩
    · exact ⟨(i + 1) % k, Nat.mod_lt _ hk0, h1.trans (zm (i + 1))⟩
  have cyc_val : ∀ p, p < k → ∀ y, s(z p, y) ∈ CE →
      (y = z (p + 1) ∧ φ s(z p, y) = f p) ∨ (y = z (p + k - 1) ∧ φ s(z p, y) = f (p + k - 1)) := by
    intro p hp y hy
    rcases nb p hp y hy with rfl | rfl
    · exact Or.inl ⟨rfl, φc p⟩
    · refine Or.inr ⟨rfl, ?_⟩
      rw [Sym2.eq_swap, ← zk p, φc]
  have memA : ∀ w y, H'.Adj w y → φ' s(w, y) ∈ A w := by
    intro w y hy
    simp only [hA, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨Or.inl ⟨y, hy, rfl⟩, (hφ'.1 w y hy).1⟩
  have memB : ∀ w, b w < q → b w ∈ A w := by
    intro w hw
    simp [hA, hw]
  have cav : ∀ p, p < k → ∀ y, s(z p, y) ∈ CE → ∀ c ∈ A (z p), φ s(z p, y) ≠ c := by
    intro p hp y hy c hc
    rcases cyc_val p hp y hy with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, aa_eq p c hc]; exact (hf p).2.1
    · rw [h]
      have : c = aa (p + k - 1 + 1) := by rw [aa_eq _ c (by rw [zk]; exact hc)]
      rw [this]; exact (hf _).2.2.1
  refine ⟨φ, ?_, ?_⟩
  · intro x y hxy
    by_cases he : s(x, y) ∈ CE
    · obtain ⟨p, hp, rfl⟩ := onc x y he
      refine ⟨?_, ?_⟩
      · rcases cyc_val p hp y he with ⟨-, h⟩ | ⟨-, h⟩
        · rw [h]; exact (hf p).1
        · rw [h]; exact (hf (p + k - 1)).1
      · by_cases hbq : b (z p) < q
        · exact cav p hp y he _ (memB _ hbq)
        · intro h
          rcases cyc_val p hp y he with ⟨-, h'⟩ | ⟨-, h'⟩
          · have := (hf p).1; omega
          · have := (hf (p + k - 1)).1; omega
    · rw [φo _ he]; exact hφ'.1 x y ((adj' x y).mpr ⟨hxy, he⟩)
  · intro x y w hxy hxw hyw
    by_cases h1 : s(x, y) ∈ CE <;> by_cases h2 : s(x, w) ∈ CE
    · obtain ⟨p, hp, rfl⟩ := onc x y h1
      rcases cyc_val p hp y h1 with ⟨ry, cy⟩ | ⟨ry, cy⟩ <;>
        rcases cyc_val p hp w h2 with ⟨rw', cw⟩ | ⟨rw', cw⟩
      · exact absurd (ry.trans rw'.symm) hyw
      · rw [cy, cw]
        have := (hf (p + k - 1)).2.2.2
        rw [show p + k - 1 + 1 = p + k by omega, fm (p + k), Nat.add_mod_right, ← fm p] at this
        exact fun h => this h.symm
      · rw [cy, cw]
        have := (hf (p + k - 1)).2.2.2
        rw [show p + k - 1 + 1 = p + k by omega, fm (p + k), Nat.add_mod_right, ← fm p] at this
        exact this
      · exact absurd (ry.trans rw'.symm) hyw
    · obtain ⟨p, hp, rfl⟩ := onc x y h1
      rw [φo _ h2]
      exact cav p hp y h1 _ (memA _ _ ((adj' _ _).mpr ⟨hxw, h2⟩))
    · obtain ⟨p, hp, rfl⟩ := onc x w h2
      rw [φo _ h1]
      exact fun h => cav p hp w h2 _ (memA _ _ ((adj' _ _).mpr ⟨hxy, h1⟩)) h.symm
    · rw [φo _ h1, φo _ h2]
      exact hφ'.2 x y w ((adj' x y).mpr ⟨hxy, h1⟩) ((adj' x w).mpr ⟨hxw, h2⟩) hyw
theorem lem2 {q : ℕ} (hq3 : 3 ≤ q) (hq4 : q ≤ 4) :
    ∀ (n : ℕ) (H : SimpleGraph V), em H = n → ∀ b : V → ℕ,
      (∀ z, dg H z + ind (b z) q + 1 ≤ q) → ∃ φ, GoodE H b q φ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H hn b hb
  by_cases hE : ∃ u v, H.Adj u v
  swap
  · push_neg at hE
    exact ⟨fun _ => 0, fun x y h => absurd h (hE x y), fun x y _ h => absurd h (hE x y)⟩
  obtain ⟨u, v, huv⟩ := hE
  rcases leaf_or_cycle H huv with ⟨l, x, hlx, hl⟩ | ⟨k, z, hk, hper, hinj, hadj⟩
  · have hlt : em (H.deleteEdges {s(l, x)}) < n := by
      rw [← hn]
      exact em_lt (deleteEdges_le _) hlx (by simp [deleteEdges_adj])
    obtain ⟨φ', hφ'⟩ := ih _ hlt _ rfl b (fun z =>
      (Nat.add_le_add_right (Nat.add_le_add_right (dg_mono (deleteEdges_le _) z) _) _).trans (hb z))
    exact leaf_step hb hlx hl hφ'
  · have hlt : em (H.deleteEdges {e | ∃ i, e = s(z i, z (i + 1))}) < n := by
      rw [← hn]
      exact em_lt (deleteEdges_le _) (hadj 0) (by simp only [deleteEdges_adj]; exact fun h => h.2 ⟨0, rfl⟩)
    obtain ⟨φ', hφ'⟩ := ih _ hlt _ rfl b (fun z =>
      (Nat.add_le_add_right (Nat.add_le_add_right (dg_mono (deleteEdges_le _) z) _) _).trans (hb z))
    exact cycle_step hq3 hq4 hb hk hper hinj hadj hφ'
end lem2
section total
variable {V : Type} [Fintype V] [DecidableEq V]
lemma greedy (G : SimpleGraph V) {q : ℕ} (hq : 1 ≤ q) (hd : ∀ v, dg G v + 1 ≤ q) :
    ∃ c : V → ℕ, (∀ v, c v < q) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  have key : ∀ S : Finset V, ∃ c : V → ℕ, (∀ v, c v < q) ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun _ => by show 0 < q; omega, by simp⟩
    | insert w S hw ih =>
      obtain ⟨c, hc, hcS⟩ := ih
      set T := (S.filter (G.Adj w)).image c with hT
      have hTc : (T.filter (· < q)).card < q := by
        have h1 := (Finset.card_filter_le T (· < q)).trans
          (Finset.card_image_le (s := S.filter (G.Adj w)) (f := c))
        have h2 : (S.filter (G.Adj w)).card ≤ dg G w := by
          unfold dg; apply Finset.card_le_card; intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
        have := hd w
        omega
      obtain ⟨col, hcol, hnot⟩ := exists_avoid T hTc
      have hne : ∀ x ∈ S, G.Adj w x → col ≠ c x := by
        intro x hx hwx h
        exact hnot (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hwx⟩, h.symm⟩)
      refine ⟨Function.update c w col, ?_, ?_⟩
      · intro v; by_cases h : v = w
        · subst h; simp [hcol]
        · simp [h, hc v]
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with hu1 | hu1 <;>
          rcases Finset.mem_insert.mp hv with hv1 | hv1
        · exact absurd (hu1.trans hv1.symm) (G.ne_of_adj huv)
        · subst hu1
          have hvw : v ≠ u := fun h => hw (h ▸ hv1)
          simp only [Function.update_self, Function.update_of_ne hvw]
          exact hne v hv1 huv
        · subst hv1
          have huw : u ≠ v := fun h => hw (h ▸ hu1)
          simp only [Function.update_self, Function.update_of_ne huw]
          exact (hne u hu1 huv.symm).symm
        · have huw : u ≠ w := fun h => hw (h ▸ hu1)
          have hvw : v ≠ w := fun h => hw (h ▸ hv1)
          simp only [Function.update_of_ne huw, Function.update_of_ne hvw]
          exact hcS u hu1 v hv1 huv
  obtain ⟨c, h1, h2⟩ := key Finset.univ
  exact ⟨c, h1, fun u v h => h2 u (Finset.mem_univ _) v (Finset.mem_univ _) h⟩
lemma max_matching (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), (∀ e ∈ M, e ∈ G.edgeSet) ∧
      (∀ e ∈ M, ∀ e' ∈ M, ∀ v, v ∈ e → v ∈ e' → e = e') ∧
      (∀ u v, G.Adj u v → (∃ e ∈ M, u ∈ e) ∨ (∃ e ∈ M, v ∈ e)) := by
  classical
  let P : Finset (Finset (Sym2 V)) := Finset.univ.filter (fun M =>
    (∀ e ∈ M, e ∈ G.edgeSet) ∧ (∀ e ∈ M, ∀ e' ∈ M, ∀ v, v ∈ e → v ∈ e' → e = e'))
  have hne : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image P Finset.card hne
  simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hM
  refine ⟨M, hM.1, hM.2, ?_⟩
  intro u v huv
  by_contra hcon
  push_neg at hcon
  obtain ⟨hu, hv⟩ := hcon
  have hnot : s(u, v) ∉ M := fun h => hu _ h (Sym2.mem_mk_left u v)
  have hP : insert s(u, v) M ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact huv
      · exact hM.1 e he
    · intro e he e' he' w hw hw'
      rcases Finset.mem_insert.mp he with he1 | he1 <;>
        rcases Finset.mem_insert.mp he' with he2 | he2
      · rw [he1, he2]
      · exfalso
        rw [he1] at hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact hu e' he2 hw'
        · exact hv e' he2 hw'
      · exfalso
        rw [he2] at hw'
        rcases Sym2.mem_iff.mp hw' with rfl | rfl
        · exact hu e he1 hw
        · exact hv e he1 hw
      · exact hM.2 e he1 e' he2 w hw hw'
  have := hmax _ hP
  rw [Finset.card_insert_of_notMem hnot] at this
  omega
theorem total_col (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (hq3 : 3 ≤ q) (hq4 : q ≤ 4)
    (hd : ∀ v, G.degree v + 1 ≤ q) : G.TotalColorable (q + 1) := by
  classical
  have hdg : ∀ v, dg G v = G.degree v := by
    intro v; unfold dg
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    congr 1; ext; simp
  obtain ⟨M, hMe, hMd, hMmax⟩ := max_matching G
  obtain ⟨c, hc, hcp⟩ := greedy G (q := q) (by omega) (fun v => by rw [hdg]; exact hd v)
  set H := G.deleteEdges (M : Set (Sym2 V)) with hH
  have adjH : ∀ x y, H.Adj x y ↔ G.Adj x y ∧ s(x, y) ∉ M := by
    intro x y; simp [hH, deleteEdges_adj]
  set b : V → ℕ := fun v => if ∃ e ∈ M, v ∈ e then c v else q with hbdef
  have hb : ∀ z, dg H z + ind (b z) q + 1 ≤ q := by
    intro z
    by_cases hz : ∃ e ∈ M, z ∈ e
    · obtain ⟨e, heM, hze⟩ := hz
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hze
      have hzw : G.Adj z w := hMe _ heM
      have hlt : dg H z + 1 ≤ dg G z :=
        dg_erase_one (show H ≤ G from deleteEdges_le _) hzw (fun h => ((adjH z w).mp h).2 heM)
      have hi : ind (b z) q ≤ 1 := ind_le _ _
      have := hd z
      rw [← hdg] at this
      omega
    · have hi : ind (b z) q = 0 := by
        simp only [ind, hbdef, if_neg hz, lt_irrefl, if_false]
      have := dg_mono (show H ≤ G from deleteEdges_le _) z
      have := hd z
      rw [← hdg] at this
      omega
  obtain ⟨φ, hφ1, hφ2⟩ := lem2 hq3 hq4 _ H rfl b hb
  have hbq : ∀ v, b v ≤ q := by
    intro v; simp only [hbdef]; split_ifs
    · exact (hc v).le
    · exact le_rfl
  let col : V ⊕ G.edgeSet → ℕ := fun x => match x with
    | Sum.inl v => b v
    | Sum.inr e => if (e : Sym2 V) ∈ M then q else φ e
  have hφq : ∀ e : G.edgeSet, (e : Sym2 V) ∉ M → φ e < q := by
    rintro ⟨e, he⟩ hn
    induction e using Sym2.ind with
    | _ x y => exact (hφ1 x y ((adjH x y).mpr ⟨he, hn⟩)).1
  have hle : ∀ x, col x < q + 1 := by
    rintro (v | e)
    · simp only [col]; have := hbq v; omega
    · simp only [col]; split_ifs with h
      · omega
      · have := hφq e h; omega
  refine ⟨fun x => ⟨col x, hle x⟩, ?_, ?_, ?_⟩
  · intro u v huv h
    have h' : b u = b v := by simpa [col] using h
    simp only [hbdef] at h'
    split_ifs at h' with hu hv hv
    · exact hcp u v huv h'
    · have := hc u; omega
    · have := hc v; omega
    · rcases hMmax u v huv with h | h
      · exact hu h
      · exact hv h
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hef ⟨v, hve, hvf⟩ h
    have h' : col (Sum.inr ⟨e, he⟩) = col (Sum.inr ⟨f, hf⟩) := by simpa using h
    simp only [col] at h' hve hvf
    have hef' : e ≠ f := fun h => hef (Subtype.ext h)
    by_cases heM : e ∈ M <;> by_cases hfM : f ∈ M
    · exact hef' (hMd e heM f hfM v hve hvf)
    · rw [if_pos heM, if_neg hfM] at h'
      have := hφq ⟨f, hf⟩ hfM; simp at this; omega
    · rw [if_neg heM, if_pos hfM] at h'
      have := hφq ⟨e, he⟩ heM; simp at this; omega
    · rw [if_neg heM, if_neg hfM] at h'
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hve
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
      have hyw : y ≠ w := fun h => hef' (by rw [h])
      exact hφ2 v y w ((adjH v y).mpr ⟨he, heM⟩) ((adjH v w).mpr ⟨hf, hfM⟩) hyw h'
  · rintro v ⟨e, he⟩ hve h
    have h' : col (Sum.inl v) = col (Sum.inr ⟨e, he⟩) := by simpa using h
    simp only [col] at h' hve
    by_cases heM : e ∈ M
    · rw [if_pos heM] at h'
      have hm : ∃ e ∈ M, v ∈ e := ⟨e, heM, hve⟩
      simp only [hbdef, if_pos hm] at h'
      have := hc v; omega
    · rw [if_neg heM] at h'
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hve
      exact (hφ1 v y ((adjH v y).mpr ⟨he, heM⟩)).2 h'.symm
theorem h1_main (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.maxDegree = 2 ∨ G.maxDegree = 3) : G.totalChromaticNumber ≤ G.maxDegree + 2 := by
  have h3 : 3 ≤ G.maxDegree + 1 := by omega
  have h4 : G.maxDegree + 1 ≤ 4 := by omega
  have hc := total_col G h3 h4 (fun v => by have := G.degree_le_maxDegree v; omega)
  exact Nat.sInf_le hc
end total
end OMA.TotalC3

section -- VertexGlue
namespace TotalFive
open SimpleGraph
private theorem align {J P : Type*} [Finite J] (a b : J → P)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ p : Equiv.Perm P, ∀ j, p (a j) = b j := by
  classical
  let := Fintype.ofFinite J
  suffices H : ∀ s : Finset J, ∃ p : Equiv.Perm P, ∀ j ∈ s, p (a j) = b j by
    obtain ⟨p, hp⟩ := H .univ
    exact ⟨p, fun j => hp j (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.trans (Equiv.swap (p (a i)) (b i)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp
    · have hji : j ≠ i := fun eq => hi (eq ▸ hj)
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (p.injective.ne (ha.ne hji))
        ((hp j hj).trans_ne (hb.ne hji)), hp _ hj]
def wing {V : Type*} (G : SimpleGraph V) (owner : G.edgeSet → Bool) (b : Bool) : SimpleGraph V where
  Adj v w := ∃ h : G.Adj v w, owner ⟨s(v, w), h⟩ = b
  symm := ⟨by
    rintro v w ⟨h, hb⟩
    refine ⟨h.symm, ?_⟩
    simpa only [Sym2.eq_swap] using hb⟩
  loopless := ⟨by rintro v ⟨h, _⟩; exact G.loopless.irrefl _ h⟩
private theorem wing_edge {V : Type*} {G : SimpleGraph V} {own : G.edgeSet → Bool}
    (e : G.edgeSet) : e.val ∈ (wing G own (own e)).edgeSet := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ v w => exact ⟨he, rfl⟩
private def liftEdge {V : Type*} {G : SimpleGraph V} (own : G.edgeSet → Bool) (e : G.edgeSet)
    (b : Bool) (h : own e = b) : (wing G own b).edgeSet :=
  ⟨e.val, by subst b; exact wing_edge e⟩
theorem glueAtVertex {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hub : V) (part : V → Bool) (owner : G.edgeSet → Bool)
    (each : ∀ (e : G.edgeSet) (v : V), v ∈ e.val → v ≠ hub → part v = owner e)
    {k : ℕ} (hk : G.degree hub + 1 ≤ k)
    (pieces : ∀ b, (wing G owner b).TotalColorable k) : G.TotalColorable k := by
  classical
  choose c hc using pieces
  let target : Option (G.incidenceSet hub) ↪ Fin k :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_option, Fintype.card_fin, G.card_incidenceSet_eq_degree] using hk))
  let subedge (e : G.edgeSet) : (wing G owner (owner e)).edgeSet := ⟨e.val, wing_edge e⟩
  let index (b : Bool) := Option {e : G.incidenceSet hub // owner ⟨e.val, e.property.1⟩ = b}
  let old (b : Bool) : index b → Fin k := fun i => match i with
    | none => c b (.inl hub)
    | some e => c b (.inr (liftEdge owner ⟨e.val.val, e.val.property.1⟩ b e.property))
  let name (b : Bool) : index b → Option (G.incidenceSet hub) := Option.map Subtype.val
  have hinj (b : Bool) : Function.Injective (old b) := by
    rintro (_ | e) (_ | f) h
    · rfl
    · exact False.elim ((hc b).2.2 hub _ f.val.property.2 h)
    · exact False.elim ((hc b).2.2 hub _ e.val.property.2 h.symm)
    · by_contra hne
      apply (hc b).2.1 _ _ _ ⟨hub, e.val.property.2, f.val.property.2⟩ h
      intro eq
      apply hne
      congr 1
      exact Subtype.ext (Subtype.ext (congrArg (fun z : (wing G owner b).edgeSet => z.val) eq))
  have asgn (b : Bool) := align (old b) (target ∘ name b) (hinj b)
    (target.injective.comp (Option.map_injective Subtype.val_injective))
  choose p hp using asgn
  let vc (v : V) := if v = hub then target none else p (part v) (c (part v) (.inl v))
  let ec (e : G.edgeSet) := p (owner e) (c (owner e) (.inr (subedge e)))
  have atHub (b : Bool) : p b (c b (.inl hub)) = target none := hp b none
  have atSide (e : G.edgeSet) (v : V) (hv : v ∈ e.val) :
      vc v = p (owner e) (c (owner e) (.inl v)) := by
    by_cases h : v = hub
    · subst v; simp [vc, atHub]
    · change (if v = hub then _ else _) = _
      rw [if_neg h]
      exact congrArg (fun b => p b (c b (.inl v))) (each e v hv h)
  have edgeAtHub (e : G.edgeSet) (h : hub ∈ e.val) :
      ec e = target (some ⟨e.val, e.property, h⟩) :=
    hp (owner e) (some ⟨⟨e.val, e.property, h⟩, rfl⟩)
  refine ⟨Sum.elim vc ec, ?_, ?_, ?_⟩
  · intro v w hadj
    let e : G.edgeSet := ⟨s(v,w), hadj⟩
    change vc v ≠ vc w
    rw [atSide e v (Sym2.mem_mk_left _ _), atSide e w (Sym2.mem_mk_right _ _)]
    exact (p _).injective.ne ((hc _).1 v w ⟨hadj, rfl⟩)
  · rintro e f hne ⟨v, hev, hfv⟩
    change ec e ≠ ec f
    by_cases hv : v = hub
    · subst v
      rw [edgeAtHub e hev, edgeAtHub f hfv]
      exact fun eq => hne (Subtype.ext (congrArg (fun x : G.incidenceSet hub => x.val) (Option.some.inj (target.injective eq))))
    · have heq := (each e v hev hv).symm.trans (each f v hfv hv)
      have hf (b : Bool) (h : owner f = b) : ec f = p b (c b (.inr (liftEdge owner f b h))) := by
        subst b; rfl
      rw [hf (owner e) heq.symm]
      exact (p _).injective.ne ((hc _).2.1 _ _ (fun eq => hne (Subtype.ext
        (congrArg (fun x : (wing G owner (owner e)).edgeSet => x.val) eq)))
        ⟨v, hev, hfv⟩)
  · intro v e he
    change vc v ≠ ec e
    rw [atSide e v he]
    exact (p _).injective.ne ((hc _).2.2 _ _ he)
end TotalFive
end
section -- Articulation
namespace TotalFive
open SimpleGraph
theorem totalColorable_of_support {V : Type*} (G : SimpleGraph V) (S : Set V)
    (hs : S.Nonempty) (ends : ∀ ⦃v w⦄, G.Adj v w → v ∈ S ∧ w ∈ S)
    {k : ℕ} (colored : (G.induce S).TotalColorable k) : G.TotalColorable k := by
  classical
  let r (v : V) : S := if h : v ∈ S then ⟨v,h⟩ else ⟨hs.choose, hs.choose_spec⟩
  have fix (v : V) (h : v ∈ S) : (r v).val = v := by simp [r, h]
  let f : G →g G.induce S := ⟨r, fun {x y} h => by
    change G.Adj (r x).val (r y).val
    rw [fix x (ends h).1, fix y (ends h).2]
    exact h⟩
  have back (e : G.edgeSet) : Sym2.map Subtype.val (f.mapEdgeSet e).val = e.val := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ v w =>
      change s((r v).val, (r w).val) = s(v,w)
      rw [fix v (ends he).1, fix w (ends he).2]
  obtain ⟨c, hv, he, hi⟩ := colored
  refine ⟨Sum.elim (fun v => c (.inl (f v))) (fun e => c (.inr (f.mapEdgeSet e))), ?_, ?_, ?_⟩
  · exact fun v w h => hv _ _ (f.map_rel' h)
  · rintro e g ne ⟨v, h₁, h₂⟩
    apply he _ _ ?_ ⟨f v, Sym2.mem_map.mpr ⟨v, h₁, rfl⟩, Sym2.mem_map.mpr ⟨v, h₂, rfl⟩⟩
    intro h
    exact ne (Subtype.ext ((back e).symm.trans ((congrArg (fun a : (G.induce S).edgeSet =>
      Sym2.map Subtype.val a.val) h).trans (back g))))
  · exact fun v e h => hi _ _ (Sym2.mem_map.mpr ⟨v, h, rfl⟩)
theorem glueInducedAtVertex {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hub : V) (part : V → Bool)
    (split : ∀ ⦃v w⦄, G.Adj v w → v ≠ hub → w ≠ hub → part v = part w)
    {k : ℕ} (hk : G.degree hub + 1 ≤ k)
    (pieces : ∀ b, (G.induce {v | v = hub ∨ part v = b}).TotalColorable k) :
    G.TotalColorable k := by
  classical
  have endpt (e : G.edgeSet) : ∃ x, x ∈ e.val ∧ x ≠ hub := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ v w =>
      by_cases h : v = hub
      · exact ⟨w, Sym2.mem_mk_right _ _, fun hw => he.ne (h.trans hw.symm)⟩
      · exact ⟨v, Sym2.mem_mk_left _ _, h⟩
  let owner (e : G.edgeSet) := part (endpt e).choose
  have each (e : G.edgeSet) (v : V) (hv : v ∈ e.val) (neq : v ≠ hub) : part v = owner e := by
    obtain ⟨hw, hn⟩ := (endpt e).choose_spec
    by_cases h : v = (endpt e).choose
    · exact congrArg part h
    · apply split _ neq hn
      have hh : s(v, (endpt e).choose) = e.val := ((Sym2.mem_and_mem_iff h).mp ⟨hv,hw⟩).symm
      exact G.mem_edgeSet.mp (hh.symm ▸ e.property)
  apply glueAtVertex G hub part owner each hk
  intro b
  let S : Set V := {v | v = hub ∨ part v = b}
  have ends ⦃v w⦄ (vw : (wing G owner b).Adj v w) : v ∈ S ∧ w ∈ S := by
    obtain ⟨ha, ho⟩ := vw
    let e : G.edgeSet := ⟨s(v,w), ha⟩
    constructor
    · by_cases hv : v = hub
      · exact Or.inl hv
      · exact Or.inr ((each e v (Sym2.mem_mk_left _ _) hv).trans ho)
    · by_cases hw : w = hub
      · exact Or.inl hw
      · exact Or.inr ((each e w (Sym2.mem_mk_right _ _) hw).trans ho)
  apply totalColorable_of_support _ S ⟨hub, Or.inl rfl⟩ ends
  have eq : (wing G owner b).induce S = G.induce S := by
    ext x y
    constructor
    · rintro ⟨h, _⟩; exact h
    · intro h
      let e : G.edgeSet := ⟨s(x.val,y.val), h⟩
      refine ⟨h, ?_⟩
      by_cases hx : x.val = hub
      · have hy : y.val ≠ hub := fun hy => h.ne (Subtype.ext (hx.trans hy.symm))
        exact (each e y.val (Sym2.mem_mk_right _ _) hy).symm.trans (y.property.resolve_left hy)
      · exact (each e x.val (Sym2.mem_mk_left _ _) hx).symm.trans (x.property.resolve_left hx)
  rw [eq]
  exact pieces b
end TotalFive
end
section -- Regularization
namespace TotalFive
open SimpleGraph
theorem totalColorable_of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {k : ℕ} (h : H.TotalColorable k) : G.TotalColorable k := by
  obtain ⟨c, hv, he, hi⟩ := h
  refine ⟨Sum.elim (fun v => c (.inl (f v))) (fun e => c (.inr (f.mapEdgeSet e))), ?_, ?_, ?_⟩
  · intro u v huv
    exact hv _ _ (f.map_rel_iff.mpr huv)
  · rintro e e' hne ⟨v, h₁, h₂⟩
    apply he _ _ (f.mapEdgeSet.injective.ne hne)
    exact ⟨f v, Sym2.mem_map.mpr ⟨v, h₁, rfl⟩, Sym2.mem_map.mpr ⟨v, h₂, rfl⟩⟩
  · intro v e hve
    exact hi _ _ (Sym2.mem_map.mpr ⟨v, hve, rfl⟩)
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
def doubleDeficient (d : ℕ) : SimpleGraph (Bool × V) where
  Adj x y := (x.1 = y.1 ∧ G.Adj x.2 y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2 ∧ G.degree x.2 < d)
  symm := ⟨by
    rintro x y (⟨hb, ha⟩ | ⟨hb, hv, h⟩)
    · exact Or.inl ⟨hb.symm, ha.symm⟩
    · exact Or.inr ⟨hb.symm, hv.symm, hv ▸ h⟩⟩
  loopless := ⟨by intro x; simp⟩
instance instDecidableDouble [DecidableEq V] (d : ℕ) : DecidableRel (doubleDeficient G d).Adj :=
  fun _ _ => inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _ ∧ _)))
def leftEmbedding (d : ℕ) : G ↪g doubleDeficient G d where
  toFun v := (false, v)
  inj' := fun _ _ h => congrArg Prod.snd h
  map_rel_iff' := by
    intro u v
    change (false = false ∧ G.Adj u v ∨ false ≠ false ∧ u = v ∧ G.degree u < d) ↔ G.Adj u v
    simp
private def layer (b : Bool) : V ↪ Bool × V where
  toFun v := (b, v)
  inj' := fun _ _ h => congrArg Prod.snd h
omit [Fintype V] in
private theorem layer_apply (b : Bool) (v : V) : layer b v = (b, v) := rfl
private theorem neighbor_double [DecidableEq V] (d : ℕ) (b : Bool) (v : V) :
    (doubleDeficient G d).neighborFinset (b, v) =
      if G.degree v < d then insert (!b, v) ((G.neighborFinset v).map (layer b))
      else (G.neighborFinset v).map (layer b) := by
  ext ⟨a, u⟩
  rw [SimpleGraph.mem_neighborFinset]
  cases b <;> cases a <;> by_cases h : G.degree v < d <;>
    simp [h, doubleDeficient, Finset.mem_map, layer_apply, eq_comm]
theorem degree_double [DecidableEq V] (d : ℕ) (b : Bool) (v : V) :
    (doubleDeficient G d).degree (b, v) = if G.degree v < d then G.degree v + 1 else G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbor_double]
  have hnot : (!b, v) ∉ (G.neighborFinset v).map (layer b) := by
    cases b <;> simp [layer_apply, Finset.mem_map]
  split <;> simp [hnot, SimpleGraph.card_neighborFinset_eq_degree]
theorem totalColorable_of_regular {d c : ℕ}
    (color : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.IsRegularOfDegree d → H.TotalColorable c)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (upper : ∀ v, G.degree v ≤ d) : G.TotalColorable c := by
  have fill (s : ℕ) : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d) → (∀ v, d ≤ H.degree v + s) →
      H.TotalColorable c := by
    induction s with
    | zero =>
      intro W _ _ H _ hi lo
      exact color H (fun v => Nat.le_antisymm (hi v) (by simpa using lo v))
    | succ s ih =>
      intro W _ _ H _ hi lo
      apply totalColorable_of_embedding (leftEmbedding H d)
      apply ih
      · rintro ⟨b, v⟩
        rw [degree_double]
        split <;> have := hi v <;> omega
      · rintro ⟨b, v⟩
        rw [degree_double]
        split <;> have := lo v <;> omega
  exact fill d G upper (fun v => by omega)
end TotalFive
end
section -- Target
namespace TotalFive
open SimpleGraph
def RegularBound (d k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree d → G.TotalColorable k

end TotalFive
end
section -- Components
namespace TotalFive
open SimpleGraph
theorem totalColorable_of_components {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (colored : ∀ C : G.ConnectedComponent, C.toSimpleGraph.TotalColorable k) : G.TotalColorable k := by
  classical
  have span (C : G.ConnectedComponent) : C.toSimpleGraph.spanningCoe.TotalColorable k := by
    apply totalColorable_of_support _ C.supp C.nonempty_supp
    · intro v w h
      obtain ⟨hv, vw⟩ := C.adj_spanningCoe_toSimpleGraph.mp h
      exact ⟨hv, C.mem_supp_of_adj_mem_supp hv vw⟩
    · simpa only [ConnectedComponent.toSimpleGraph, induce_spanningCoe] using colored C
  choose c hc using span
  let own (e : G.edgeSet) := G.connectedComponentMk e.val.out.1
  have eqOwn (e : G.edgeSet) (v : V) (hv : v ∈ e.val) : G.connectedComponentMk v = own e := by
    by_cases h : v = e.val.out.1
    · exact congrArg G.connectedComponentMk h
    · have he := (Sym2.mem_and_mem_iff h).mp ⟨hv, Sym2.out_fst_mem _⟩
      exact ConnectedComponent.connectedComponentMk_eq_of_adj (G.mem_edgeSet.mp (he ▸ e.property))
  have onComp (e : G.edgeSet) : e.val ∈ (own e).toSimpleGraph.spanningCoe.edgeSet := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ v w =>
      exact ((own ⟨s(v,w),he⟩).adj_spanningCoe_toSimpleGraph).mpr
        ⟨eqOwn ⟨s(v,w),he⟩ v (Sym2.mem_mk_left _ _), he⟩
  let ec (e : G.edgeSet) := c (own e) (.inr ⟨e.val, onComp e⟩)
  let vc (v : V) := c (G.connectedComponentMk v) (.inl v)
  have toComp (e : G.edgeSet) (C : G.ConnectedComponent) (h : own e = C) :
      ec e = c C (.inr ⟨e.val, h ▸ onComp e⟩) := by subst C; rfl
  refine ⟨Sum.elim vc ec, ?_, ?_, ?_⟩
  · intro v w vw
    have h := ConnectedComponent.connectedComponentMk_eq_of_adj vw
    change c (G.connectedComponentMk v) (.inl v) ≠ c (G.connectedComponentMk w) (.inl w)
    rw [← h]
    exact (hc _).1 v w ((G.connectedComponentMk v).adj_spanningCoe_toSimpleGraph.mpr ⟨rfl, vw⟩)
  · rintro e f ne ⟨v, hv, hw⟩
    change ec e ≠ ec f
    rw [toComp e _ (eqOwn e v hv).symm, toComp f _ (eqOwn f v hw).symm]
    apply (hc _).2.1 _ _ ?_ ⟨v,hv,hw⟩
    exact fun h => ne (Subtype.ext (congrArg (fun a : (G.connectedComponentMk v).toSimpleGraph.spanningCoe.edgeSet => a.val) h))
  · intro v e hv
    change vc v ≠ ec e
    rw [toComp e _ (eqOwn e v hv).symm]
    exact (hc _).2.2 v _ hv
theorem regularBound_of_connected {d k : ℕ}
    (color : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.Connected → G.IsRegularOfDegree d → G.TotalColorable k) :
    RegularBound d k := by
  classical
  intro V _ _ G _ h
  apply totalColorable_of_components G
  intro C
  let : Fintype C := Fintype.ofFinite C
  apply color C.toSimpleGraph C.connected_toSimpleGraph
  intro v
  let H := G.induce C.supp
  have eqn := degree_induce_of_neighborSet_subset (G := G) (s := C.supp) (v := v)
    (fun _ hv => C.mem_supp_of_adj_mem_supp v.property hv)
  have irrel (a b : Fintype (H.neighborSet v)) :
      @SimpleGraph.degree C H v a = @SimpleGraph.degree C H v b := by
    rw [Subsingleton.elim a b]
  exact (irrel _ _).trans (eqn.trans (h v.val))
end TotalFive
end
section -- SmallOrder
namespace TotalFive
open SimpleGraph
private def sumLabel {V : Type*} {q : ℕ} [NeZero q] (lab : V → Fin q) : Sym2 V → Fin q :=
  Sym2.lift ⟨fun x y => lab x + lab y, fun _ _ => add_comm _ _⟩
private theorem sumLabel_mk {V : Type*} {q : ℕ} [NeZero q] (lab : V → Fin q) (u v : V) :
    sumLabel lab s(u,v) = lab u + lab v := rfl
theorem totalColorable_by_sum {V : Type*} {q : ℕ} [NeZero q] (G : SimpleGraph V) (lab : V ↪ Fin q)
    (two : Function.Injective (fun a : Fin q => a + a)) : G.TotalColorable q := by
  refine ⟨Sum.elim (fun v => lab v + lab v) (fun e => sumLabel lab e.val), ?_, ?_, ?_⟩
  · intro u v huv eq
    exact huv.ne (lab.injective (two eq))
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hne ⟨v, hv, hv'⟩ eq
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv'
    change lab v + lab u = lab v + lab w at eq
    have h := lab.injective (add_left_cancel eq)
    subst w
    exact hne rfl
  · rintro v ⟨e, he⟩ hv eq
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv
    change lab v + lab v = lab v + lab u at eq
    exact (G.mem_edgeSet.mp he).ne (lab.injective (add_left_cancel eq))
theorem five_colors_of_order_le_five {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : Fintype.card V ≤ 5) : G.TotalColorable 5 := by
  obtain ⟨lab⟩ := Function.Embedding.nonempty_of_card_le (β := Fin 5) (by simpa using h)
  exact totalColorable_by_sum G lab (by decide)
theorem seven_colors_of_order_le_seven {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : Fintype.card V ≤ 7) : G.TotalColorable 7 := by
  obtain ⟨lab⟩ := Function.Embedding.nonempty_of_card_le (β := Fin 7) (by simpa using h)
  exact totalColorable_by_sum G lab (by decide)
end TotalFive
end
section -- ForestPartition
namespace ForestPartition
open SimpleGraph SimpleGraph.Walk
section WalkHelpers
variable {V : Type*} {G : SimpleGraph V}
def IsForestColoring (G : SimpleGraph V) (c : V → Bool) : Prop :=
  (G.induce {v : V | c v = false}).IsAcyclic ∧ (G.induce {v : V | c v = true}).IsAcyclic
lemma IsForestColoring.not {c : V → Bool} (hc : IsForestColoring G c) :
    IsForestColoring G (fun v => !c v) := by
  constructor
  · have hset : {v : V | (!c v) = false} = {v : V | c v = true} := by
      ext v; cases c v <;> simp
    rw [hset]
    exact hc.2
  · have hset : {v : V | (!c v) = true} = {v : V | c v = false} := by
      ext v; cases c v <;> simp
    rw [hset]
    exact hc.1
def walkInduce {S : Set V} (T : Set V) :
    ∀ {u v : S} (p : (G.induce S).Walk u v) (h : ∀ x ∈ p.support, x.1 ∈ T),
      (G.induce T).Walk ⟨u.1, h u p.start_mem_support⟩ ⟨v.1, h v p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | _, _, @Walk.cons _ _ _ w _ hadj p, h =>
      let h' : ∀ x ∈ p.support, x.1 ∈ T := fun x hx => h x (List.mem_cons_of_mem _ hx)
      .cons (v := (⟨w.1, h' w p.start_mem_support⟩ : T))
        (induce_adj.mpr (induce_adj.mp hadj)) (walkInduce T p h')
@[simp]
lemma map_val_support_walkInduce {S : Set V} (T : Set V) {u v : S} (p : (G.induce S).Walk u v)
    (h : ∀ x ∈ p.support, x.1 ∈ T) :
    (walkInduce T p h).support.map Subtype.val = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons hadj p ih =>
      simp only [walkInduce, Walk.support_cons, List.map_cons]
      exact congrArg _ (ih _)
@[simp]
lemma length_walkInduce {S : Set V} (T : Set V) {u v : S} (p : (G.induce S).Walk u v)
    (h : ∀ x ∈ p.support, x.1 ∈ T) :
    (walkInduce T p h).length = p.length := by
  induction p with
  | nil => rfl
  | cons hadj p ih =>
      simp only [walkInduce, Walk.length_cons]
      exact congrArg Nat.succ (ih _)
lemma isCycle_walkInduce {S : Set V} (T : Set V) {u : S} {p : (G.induce S).Walk u u}
    (hp : p.IsCycle) (h : ∀ x ∈ p.support, x.1 ∈ T) :
    (walkInduce T p h).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def]
    have hnotnil : ¬ (walkInduce T p h).Nil := by
      rw [Walk.not_nil_iff_lt_length, length_walkInduce]
      have := hp.three_le_length
      omega
    rw [Walk.support_tail_of_not_nil _ hnotnil]
    have hmap : ((walkInduce T p h).support.tail).map Subtype.val =
        p.support.tail.map Subtype.val := by
      rw [List.map_tail, List.map_tail, map_val_support_walkInduce]
    have hnodup : (p.support.tail.map Subtype.val).Nodup :=
      hp.support_nodup.map Subtype.val_injective
    rw [← hmap] at hnodup
    exact List.Nodup.of_map Subtype.val hnodup
  · rw [length_walkInduce]
    exact hp.three_le_length
def walkToInduce (T : Set V) :
    ∀ {u v : V} (p : G.Walk u v) (h : ∀ x ∈ p.support, x ∈ T),
      (G.induce T).Walk ⟨u, h u p.start_mem_support⟩ ⟨v, h v p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | _, _, @Walk.cons _ _ _ w _ hadj p, h =>
      let h' : ∀ x ∈ p.support, x ∈ T := fun x hx => h x (List.mem_cons_of_mem _ hx)
      .cons (v := (⟨w, h' w p.start_mem_support⟩ : T)) hadj (walkToInduce T p h')
def walkFromInduce {S : Set V} :
    ∀ {u v : S}, (G.induce S).Walk u v → G.Walk u.1 v.1
  | _, _, .nil => .nil
  | _, _, .cons hadj p => .cons (induce_adj.mp hadj) (walkFromInduce p)
@[simp]
lemma support_walkFromInduce {S : Set V} {u v : S} (p : (G.induce S).Walk u v) :
    (walkFromInduce p).support = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons hadj p ih =>
      simp only [walkFromInduce, Walk.support_cons, List.map_cons, ih]
lemma isPath_walkFromInduce {S : Set V} {u v : S} {p : (G.induce S).Walk u v}
    (hp : p.IsPath) : (walkFromInduce p).IsPath := by
  rw [Walk.isPath_def, support_walkFromInduce]
  exact hp.support_nodup.map Subtype.val_injective
lemma mem_support_of_walk_leaving {H : SimpleGraph V} {x : V} {A : Set V}
    (hno : ∀ a ∈ A, ∀ y, H.Adj a y → y ∈ A ∨ y = x)
    {u v : V} (p : H.Walk u v) (hu : u ∈ A) (hv : v ∉ A) :
    x ∈ p.support := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons u u' v hadj p ih =>
      rcases hno u hu u' hadj with hu'A | rfl
      · exact List.mem_cons_of_mem _ (ih hu'A hv)
      · exact List.mem_cons_of_mem _ p.start_mem_support
lemma support_path_subset_insert_of_no_edge {H : SimpleGraph V} {x : V} {A : Set V}
    (hno : ∀ a ∈ A, ∀ y, H.Adj a y → y ∈ A ∨ y = x) :
    ∀ {u : V} (p : H.Walk u x), p.IsPath → u ∈ A → ∀ z ∈ p.support, z ∈ insert x A
  | _, .nil, _, _, z, hz => by
      rw [Walk.mem_support_nil_iff.mp hz]
      exact Set.mem_insert x A
  | u, @Walk.cons _ _ _ u' _ hadj p, hp, hu, z, hz => by
      have hp' := (Walk.cons_isPath_iff hadj p).mp hp
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Set.mem_insert_of_mem x hu
      · rcases hno u hu u' hadj with hu'A | hu'x
        · exact support_path_subset_insert_of_no_edge hno p hp'.1 hu'A z hz'
        · subst hu'x
          have hnil : p.Nil := Walk.isPath_iff_nil.mp hp'.1
          rw [hnil.eq_nil, Walk.mem_support_nil_iff] at hz'
          rw [hz']
          exact Set.mem_insert u' A
lemma path_avoids_sep {H : SimpleGraph V} {x : V} {A : Set V}
    (hno : ∀ a ∈ A, ∀ y, H.Adj a y → y ∈ A ∨ y = x) :
    ∀ {u v : V} (p : H.Walk u v), p.IsPath → u ∉ A → v ∉ A → ∀ z ∈ p.support, z ∉ A
  | _, _, .nil, _, hu, _, z, hz => by
      rw [Walk.mem_support_nil_iff.mp hz]
      exact hu
  | u, v, @Walk.cons _ _ _ u' _ hadj p, hp, hu, hv, z, hz => by
      have hp' := (Walk.cons_isPath_iff hadj p).mp hp
      by_cases hu'A : u' ∈ A
      · have hux : u = x := (hno u' hu'A u hadj.symm).resolve_left hu
        have hxmem : x ∈ p.support := mem_support_of_walk_leaving hno p hu'A hv
        exact (hp'.2 (hux ▸ hxmem)).elim
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact hu
        · exact path_avoids_sep hno p hp'.1 hu'A hv z hz'
lemma isAcyclic_induce_insert_of_not_reachable {A : Set V} {u : V}
    (hA : (G.induce A).IsAcyclic)
    (hsep : ∀ x (hx : x ∈ A) y (hy : y ∈ A),
      G.Adj u x → G.Adj u y → x ≠ y → ¬ (G.induce A).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    (G.induce (insert u A)).IsAcyclic := by
  let _ := Classical.decEq V
  intro w p hp
  let u' : (insert u A : Set V) := ⟨u, Set.mem_insert u A⟩
  by_cases hmem : u' ∈ p.support
  · let q := p.rotate u' hmem
    have hq : q.IsCycle := hp.rotate hmem
    have hqlen : 3 ≤ q.length := hq.three_le_length
    have hqnn : ¬ q.Nil := hq.not_nil
    let qt := q.tail
    have hqt_add : qt.length + 1 = q.length := q.length_tail_add_one hqnn
    have hqtlen : 2 ≤ qt.length := by omega
    have hqtnn : ¬ qt.Nil := by
      rw [Walk.not_nil_iff_lt_length]
      omega
    let r := qt.dropLast
    have hsupp_qt : qt.support = q.support.tail := q.support_tail_of_not_nil hqnn
    have hnodup_qt : qt.support.Nodup := hsupp_qt ▸ hq.support_nodup
    have hu_not_r : u' ∉ r.support := by
      intro hru
      have hconcat : r.support ++ [u'] = qt.support := qt.support_dropLast_concat hqtnn
      rw [← hconcat, List.nodup_append] at hnodup_qt
      exact hnodup_qt.2.2 u' hru u' (List.mem_singleton.mpr rfl) rfl
    have hrA : ∀ x ∈ r.support, x.1 ∈ A := by
      intro x hx
      rcases x.2 with hxu | hxA
      · have hxeq : x = u' := Subtype.ext hxu
        exact (hu_not_r (hxeq ▸ hx)).elim
      · exact hxA
    let rA := walkInduce A r hrA
    have hadj1 : G.Adj u q.snd.1 := q.adj_snd hqnn
    have hadj2 : G.Adj u q.penultimate.1 := (q.adj_penultimate hqnn).symm
    have hpen : qt.penultimate = q.penultimate := by
      dsimp only [qt, Walk.penultimate]
      rw [q.getVert_tail]
      have hsub : q.tail.length - 1 + 1 = q.length - 1 := by
        have := q.length_tail_add_one hqnn
        omega
      rw [hsub]
    have hne : q.snd.1 ≠ q.penultimate.1 := by
      intro heq
      exact hq.snd_ne_penultimate (Subtype.ext heq)
    have hpenA : q.penultimate.1 ∈ A := hpen ▸ hrA qt.penultimate r.end_mem_support
    have hreach : (G.induce A).Reachable
        ⟨q.snd.1, hrA q.snd r.start_mem_support⟩
        ⟨q.penultimate.1, hpenA⟩ := by
      have hreach0 : (G.induce A).Reachable
          ⟨q.snd.1, hrA q.snd r.start_mem_support⟩
          ⟨qt.penultimate.1, hrA qt.penultimate r.end_mem_support⟩ := ⟨rA⟩
      have hval : qt.penultimate.1 = q.penultimate.1 := congrArg Subtype.val hpen
      have heq_sub : (⟨qt.penultimate.1, hrA qt.penultimate r.end_mem_support⟩ : A) =
          ⟨q.penultimate.1, hpenA⟩ := Subtype.ext hval
      rwa [← heq_sub]
    exact hsep q.snd.1 (hrA q.snd r.start_mem_support)
      q.penultimate.1 hpenA hadj1 hadj2 hne hreach
  · have hpA : ∀ x ∈ p.support, x.1 ∈ A := by
      intro x hx
      rcases x.2 with hxu | hxA
      · have hxeq : x = u' := Subtype.ext hxu
        exact (hmem (hxeq ▸ hx)).elim
      · exact hxA
    exact hA (walkInduce A p hpA) (isCycle_walkInduce A hp hpA)
lemma isAcyclic_induce_insert_of_unique_adj {A : Set V} {u : V}
    (hA : (G.induce A).IsAcyclic)
    (huniq : ∀ x ∈ A, ∀ y ∈ A, G.Adj u x → G.Adj u y → x = y) :
    (G.induce (insert u A)).IsAcyclic :=
  isAcyclic_induce_insert_of_not_reachable hA fun x hx y hy hux huy hne =>
    (hne (huniq x hx y hy hux huy)).elim
lemma not_reachable_induce_insert_of_unique_adj {A : Set V} {u a b : V}
    (ha : a ∈ A) (hb : b ∈ A) (hu : u ∉ A)
    (hnot : ¬ (G.induce A).Reachable ⟨a, ha⟩ ⟨b, hb⟩)
    (huniq : ∀ x ∈ A, ∀ y ∈ A, G.Adj u x → G.Adj u y → x = y) :
    ¬ (G.induce (insert u A)).Reachable ⟨a, Set.mem_insert_of_mem u ha⟩
        ⟨b, Set.mem_insert_of_mem u hb⟩ := by
  let _ := Classical.decEq V
  intro hreach
  obtain ⟨q, hq⟩ := hreach.exists_isPath
  let u' : (insert u A : Set V) := ⟨u, Set.mem_insert u A⟩
  by_cases hmem : u' ∈ q.support
  · let q₁ := q.takeUntil u' hmem
    let q₂ := q.dropUntil u' hmem
    have hq₁_ne : ¬ q₁.Nil := by
      intro hnil
      have heq : a = u := congrArg Subtype.val hnil.eq
      exact hu (heq ▸ ha)
    have hq₂_ne : ¬ q₂.Nil := by
      intro hnil
      have heq : b = u := (congrArg Subtype.val hnil.eq).symm
      exact hu (heq ▸ hb)
    have hspec : q₁.append q₂ = q := q.take_spec hmem
    have hnodup : (q₁.support ++ q₂.support.tail).Nodup := by
      rw [← Walk.support_append, hspec]
      exact hq.support_nodup
    have hdisj := (List.nodup_append.mp hnodup).2.2
    let x₁ := q₁.penultimate
    let x₂ := q₂.snd
    have hadj₁ : G.Adj u x₁.1 := (q₁.adj_penultimate hq₁_ne).symm
    have hadj₂ : G.Adj u x₂.1 := q₂.adj_snd hq₂_ne
    have hx₁_mem : x₁ ∈ q₁.support := q₁.getVert_mem_support (q₁.length - 1)
    have hx₂_mem : x₂ ∈ q₂.support.tail := by
      rw [← q₂.support_tail_of_not_nil hq₂_ne]
      exact q₂.tail.start_mem_support
    have hne : x₁ ≠ x₂ := hdisj x₁ hx₁_mem x₂ hx₂_mem
    have hx₁A : x₁.1 ∈ A := by
      rcases x₁.2 with hx₁u | hx₁A
      · exact (hadj₁.ne hx₁u.symm).elim
      · exact hx₁A
    have hx₂A : x₂.1 ∈ A := by
      rcases x₂.2 with hx₂u | hx₂A
      · exact (hadj₂.ne hx₂u.symm).elim
      · exact hx₂A
    exact hne (Subtype.ext (huniq x₁.1 hx₁A x₂.1 hx₂A hadj₁ hadj₂))
  · have hqA : ∀ x ∈ q.support, x.1 ∈ A := by
      intro x hx
      rcases x.2 with hxu | hxA
      · have hxeq : x = u' := Subtype.ext hxu
        exact (hmem (hxeq ▸ hx)).elim
      · exact hxA
    exact hnot ⟨walkInduce A q hqA⟩
lemma degree_induce_le [Fintype V] [DecidableRel G.Adj] {s : Set V} [DecidablePred (· ∈ s)]
    (u : s) :
    (G.induce s).degree u ≤ G.degree u.1 := by
  let _ := Classical.decEq V
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, mem_neighborFinset, induce_adj] at hx ⊢
    exact hx
  · intro x _ y _ hxy
    exact Subtype.ext hxy
lemma degree_induce_add_one_le_of_adj_notMem [Fintype V] [DecidableRel G.Adj]
    {s : Set V} [DecidablePred (· ∈ s)] (u : s) {w : V} (hw : w ∉ s) (hadj : G.Adj u.1 w) :
    (G.induce s).degree u + 1 ≤ G.degree u.1 := by
  let _ := Classical.decEq V
  have hwmem : w ∈ G.neighborFinset u.1 := (mem_neighborFinset G u.1 w).mpr hadj
  have hle : (G.induce s).degree u ≤ ((G.neighborFinset u.1).erase w).card := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, mem_neighborFinset, induce_adj, Finset.mem_erase] at hx ⊢
      exact ⟨fun hxw => hw (hxw ▸ x.2), hx⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
  have hcard : ((G.neighborFinset u.1).erase w).card + 1 = G.degree u.1 := by
    rw [Finset.card_erase_add_one hwmem, card_neighborFinset_eq_degree]
  omega
lemma exists_adj_dist_lt_of_connected {H : SimpleGraph V} (hconn : H.Connected)
    {v x : V} (hne : x ≠ v) :
    ∃ w : V, H.Adj x w ∧ H.dist v w < H.dist v x := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x v
  have hpos : 0 < p.length := by
    rw [hp]
    exact hconn.pos_dist_of_ne hne
  have hnn : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr hpos
  refine ⟨p.snd, p.adj_snd hnn, ?_⟩
  have hle : H.dist p.snd v ≤ p.tail.length := dist_le p.tail
  have htail : p.tail.length + 1 = p.length := p.length_tail_add_one hnn
  have h1 : H.dist v p.snd = H.dist p.snd v := dist_comm
  have h2 : H.dist v x = H.dist x v := dist_comm
  omega
lemma isAcyclic_induce_of_subinduce {S : Set V} {c : V → Bool} {c₁ : S → Bool} {col : Bool}
    (hagree : ∀ u (hu : u ∈ S), c u = c₁ ⟨u, hu⟩)
    (hacyc : ((G.induce S).induce {z : S | c₁ z = col}).IsAcyclic) :
    (G.induce {v : V | v ∈ S ∧ c v = col}).IsAcyclic := by
  let f : G.induce {v : V | v ∈ S ∧ c v = col} →g (G.induce S).induce {z : S | c₁ z = col} :=
    { toFun := fun u => ⟨⟨u.1, u.2.1⟩, (hagree u.1 u.2.1).symm.trans u.2.2⟩
      map_rel' := id }
  refine hacyc.comap f ?_
  intro u v huv
  exact Subtype.ext (congrArg (fun z => z.1.1) huv)
noncomputable def sortDesc [DecidableEq V] (d : V → ℕ) (S : Finset V) : List V :=
  S.toList.insertionSort (fun x y => d y ≤ d x)
lemma sortDesc_perm [DecidableEq V] (d : V → ℕ) (S : Finset V) :
    List.Perm (sortDesc d S) S.toList :=
  List.perm_insertionSort _ _
lemma sortDesc_nodup [DecidableEq V] (d : V → ℕ) (S : Finset V) :
    (sortDesc d S).Nodup :=
  (sortDesc_perm d S).nodup_iff.mpr S.nodup_toList
lemma mem_sortDesc [DecidableEq V] (d : V → ℕ) (S : Finset V) {x : V} :
    x ∈ sortDesc d S ↔ x ∈ S := by
  rw [(sortDesc_perm d S).mem_iff, Finset.mem_toList]
lemma sortDesc_pairwise [DecidableEq V] (d : V → ℕ) (S : Finset V) :
    (sortDesc d S).Pairwise (fun x y => d y ≤ d x) := by
  let r : V → V → Prop := fun x y => d y ≤ d x
  have : Std.Total r := ⟨fun x y => le_total (d y) (d x)⟩
  have : IsTrans V r := ⟨fun _ _ _ h₁ h₂ => le_trans h₂ h₁⟩
  exact List.pairwise_insertionSort r S.toList
lemma dist_le_of_split_sortDesc [DecidableEq V] {d : V → ℕ} {S : Finset V}
    {l₁ l₂ : List V} {u y : V} (heq : sortDesc d S = l₁ ++ u :: l₂) (hy : y ∈ l₁) :
    d u ≤ d y := by
  have hp := sortDesc_pairwise d S
  rw [heq, List.pairwise_append] at hp
  exact hp.2.2 y hy u List.mem_cons_self
end WalkHelpers
section GreedyOrdering
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
def GoodOrder [DecidableEq V] (S : Finset V) : List V → Prop
  | [] => True
  | u :: L => u ∉ S ∧ (S.filter (G.Adj u)).card ≤ 3 ∧ GoodOrder (insert u S) L
lemma goodOrder_of_forall_split [DecidableEq V] {S : Finset V} {L : List V}
    (hdeg : ∀ x ∈ L, G.degree x ≤ 4)
    (hnodup : L.Nodup)
    (hdisj : ∀ x ∈ L, x ∉ S)
    (hstep : ∀ l₁ u l₂, L = l₁ ++ u :: l₂ →
      G.degree u ≤ 3 ∨ ∃ w, G.Adj u w ∧ w ∉ S ∧ w ∉ l₁) :
    GoodOrder G S L := by
  induction L generalizing S with
  | nil => trivial
  | cons u L ih =>
      simp only [List.nodup_cons] at hnodup
      have huS : u ∉ S := hdisj u List.mem_cons_self
      have hcard : (S.filter (G.Adj u)).card ≤ 3 := by
        rcases hstep [] u L rfl with h3 | ⟨w, hadj, hwS, _⟩
        · have hsub : S.filter (G.Adj u) ⊆ G.neighborFinset u := by
            intro x hx
            simp only [Finset.mem_filter, mem_neighborFinset] at hx ⊢
            exact hx.2
          exact (Finset.card_le_card hsub).trans (by simpa [card_neighborFinset_eq_degree] using h3)
        · have hsub : S.filter (G.Adj u) ⊆ (G.neighborFinset u).erase w := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_erase, mem_neighborFinset] at hx ⊢
            exact ⟨fun hxw => hwS (hxw ▸ hx.1), hx.2⟩
          have hwmem : w ∈ G.neighborFinset u := (mem_neighborFinset G u w).mpr hadj
          have herase : ((G.neighborFinset u).erase w).card + 1 = G.degree u := by
            rw [Finset.card_erase_add_one hwmem, card_neighborFinset_eq_degree]
          have h4 := hdeg u List.mem_cons_self
          have := Finset.card_le_card hsub
          omega
      refine ⟨huS, hcard, ih (fun x hx => hdeg x (List.mem_cons_of_mem _ hx)) hnodup.2 ?_ ?_⟩
      · intro x hx hxins
        rcases Finset.mem_insert.mp hxins with rfl | hxS
        · exact hnodup.1 hx
        · exact hdisj x (List.mem_cons_of_mem _ hx) hxS
      · intro l₁ x l₂ heq
        rcases hstep (u :: l₁) x l₂ (by simp [heq]) with h3 | ⟨w, hadj, hwS, hwl⟩
        · exact Or.inl h3
        · refine Or.inr ⟨w, hadj, ?_, fun h => hwl (List.mem_cons_of_mem _ h)⟩
          intro hwins
          rcases Finset.mem_insert.mp hwins with rfl | hwS'
          · exact hwl List.mem_cons_self
          · exact hwS hwS'
omit [Fintype V] in
lemma exists_color_unique_adj [DecidableEq V] {S : Finset V} {u : V} (c : V → Bool)
    (hcard : (S.filter (G.Adj u)).card ≤ 3) :
    ∃ col : Bool, ∀ x ∈ S, ∀ y ∈ S,
      c x = col → c y = col → G.Adj u x → G.Adj u y → x = y := by
  let N₀ := S.filter (fun x => G.Adj u x ∧ c x = false)
  let N₁ := S.filter (fun x => G.Adj u x ∧ c x = true)
  have hsum : N₀.card + N₁.card = (S.filter (G.Adj u)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [N₀, N₁, Finset.mem_union, Finset.mem_filter]
      cases c x <;> simp
    · rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [N₀, N₁, Finset.mem_filter] at hx0 hx1
      exact Bool.false_ne_true (hx0.2.2.symm.trans hx1.2.2)
  by_cases h0 : N₀.card ≤ 1
  · refine ⟨false, fun x hx y hy hcx hcy hux huy => ?_⟩
    exact Finset.card_le_one.mp h0 x (Finset.mem_filter.mpr ⟨hx, hux, hcx⟩)
      y (Finset.mem_filter.mpr ⟨hy, huy, hcy⟩)
  · have h1 : N₁.card ≤ 1 := by omega
    refine ⟨true, fun x hx y hy hcx hcy hux huy => ?_⟩
    exact Finset.card_le_one.mp h1 x (Finset.mem_filter.mpr ⟨hx, hux, hcx⟩)
      y (Finset.mem_filter.mpr ⟨hy, huy, hcy⟩)
omit [Fintype V] in
lemma greedy_extend_coloring [DecidableEq V] {S₀ : Finset V} {L : List V} {c₀ : V → Bool}
    (hgood : GoodOrder G S₀ L)
    (hacyc₀ : (G.induce {x : V | x ∈ S₀ ∧ c₀ x = false}).IsAcyclic)
    (hacyc₁ : (G.induce {x : V | x ∈ S₀ ∧ c₀ x = true}).IsAcyclic) :
    ∃ c : V → Bool,
      (∀ x ∈ S₀, c x = c₀ x) ∧
      (G.induce {x : V | x ∈ S₀ ∪ L.toFinset ∧ c x = false}).IsAcyclic ∧
      (G.induce {x : V | x ∈ S₀ ∪ L.toFinset ∧ c x = true}).IsAcyclic ∧
      (∀ a b (ha : a ∈ S₀) (hb : b ∈ S₀) (hca : c₀ a = false) (hcb : c₀ b = false),
        ¬ (G.induce {x : V | x ∈ S₀ ∧ c₀ x = false}).Reachable ⟨a, ha, hca⟩ ⟨b, hb, hcb⟩ →
        ∀ (ha' : a ∈ S₀ ∪ L.toFinset) (hb' : b ∈ S₀ ∪ L.toFinset)
          (hca' : c a = false) (hcb' : c b = false),
        ¬ (G.induce {x : V | x ∈ S₀ ∪ L.toFinset ∧ c x = false}).Reachable
            ⟨a, ha', hca'⟩ ⟨b, hb', hcb'⟩) := by
  induction L generalizing S₀ c₀ with
  | nil =>
      have hS : S₀ ∪ ([] : List V).toFinset = S₀ := by simp
      refine ⟨c₀, fun _ _ => rfl, ?_, ?_, ?_⟩
      · rw [hS]; exact hacyc₀
      · rw [hS]; exact hacyc₁
      · intro a b ha hb hca hcb hnot ha' hb' hca' hcb' hreach
        obtain ⟨p⟩ := hreach
        exact hnot ⟨walkInduce {x : V | x ∈ S₀ ∧ c₀ x = false} p
          (fun x _ => ⟨by simpa using x.2.1, x.2.2⟩)⟩
  | cons u L ih =>
      rcases hgood with ⟨huS, hcard, hgood'⟩
      obtain ⟨col, huniq⟩ := exists_color_unique_adj G c₀ hcard
      let S₁ : Finset V := insert u S₀
      let c₁ : V → Bool := Function.update c₀ u col
      have hc₁_eq : ∀ x ∈ S₀, c₁ x = c₀ x := fun x hx =>
        Function.update_of_ne (by rintro rfl; exact huS hx) col c₀
      have hset_false :
          {x : V | x ∈ S₁ ∧ c₁ x = false} =
          if col = false then insert u {x : V | x ∈ S₀ ∧ c₀ x = false}
          else {x : V | x ∈ S₀ ∧ c₀ x = false} := by
        ext x
        by_cases hxu : x = u
        · subst hxu
          cases col <;> simp [S₁, c₁, huS]
        · cases col <;> simp [S₁, c₁, hxu]
      have hset_true :
          {x : V | x ∈ S₁ ∧ c₁ x = true} =
          if col = true then insert u {x : V | x ∈ S₀ ∧ c₀ x = true}
          else {x : V | x ∈ S₀ ∧ c₀ x = true} := by
        ext x
        by_cases hxu : x = u
        · subst hxu
          cases col <;> simp [S₁, c₁, huS]
        · cases col <;> simp [S₁, c₁, hxu]
      have hacyc₁_false : (G.induce {x : V | x ∈ S₁ ∧ c₁ x = false}).IsAcyclic := by
        rw [hset_false]
        cases col
        · rw [if_pos rfl]
          exact isAcyclic_induce_insert_of_unique_adj hacyc₀
            (fun x hx y hy hux huy => huniq x hx.1 y hy.1 hx.2 hy.2 hux huy)
        · rw [if_neg Bool.false_ne_true.symm]
          exact hacyc₀
      have hacyc₁_true : (G.induce {x : V | x ∈ S₁ ∧ c₁ x = true}).IsAcyclic := by
        rw [hset_true]
        cases col
        · rw [if_neg Bool.false_ne_true]
          exact hacyc₁
        · rw [if_pos rfl]
          exact isAcyclic_induce_insert_of_unique_adj hacyc₁
            (fun x hx y hy hux huy => huniq x hx.1 y hy.1 hx.2 hy.2 hux huy)
      have hstep_not_reach :
          ∀ a b (ha : a ∈ S₀) (hb : b ∈ S₀) (hca : c₀ a = false) (hcb : c₀ b = false),
            ¬ (G.induce {x : V | x ∈ S₀ ∧ c₀ x = false}).Reachable ⟨a, ha, hca⟩ ⟨b, hb, hcb⟩ →
            ¬ (G.induce {x : V | x ∈ S₁ ∧ c₁ x = false}).Reachable
                ⟨a, Finset.mem_insert_of_mem ha, (hc₁_eq a ha).trans hca⟩
                ⟨b, Finset.mem_insert_of_mem hb, (hc₁_eq b hb).trans hcb⟩ := by
        intro a b ha hb hca hcb hnot hreach
        cases hcol : col
        · have hsub : {x : V | x ∈ S₁ ∧ c₁ x = false} =
              insert u {x : V | x ∈ S₀ ∧ c₀ x = false} := by
            rw [hset_false, hcol, if_pos rfl]
          have hreach' : (G.induce (insert u {x : V | x ∈ S₀ ∧ c₀ x = false})).Reachable
              ⟨a, Set.mem_insert_of_mem u ⟨ha, hca⟩⟩
              ⟨b, Set.mem_insert_of_mem u ⟨hb, hcb⟩⟩ := by
            obtain ⟨p⟩ := hreach
            exact ⟨walkInduce (insert u {x : V | x ∈ S₀ ∧ c₀ x = false}) p (fun x _ => hsub ▸ x.2)⟩
          exact not_reachable_induce_insert_of_unique_adj (A := {x : V | x ∈ S₀ ∧ c₀ x = false})
            ⟨ha, hca⟩ ⟨hb, hcb⟩ (fun h => huS h.1) hnot
            (fun x hx y hy hux huy => huniq x hx.1 y hy.1 (hx.2.trans hcol.symm)
              (hy.2.trans hcol.symm) hux huy) hreach'
        · have hsub : {x : V | x ∈ S₁ ∧ c₁ x = false} = {x : V | x ∈ S₀ ∧ c₀ x = false} := by
            rw [hset_false, hcol, if_neg Bool.false_ne_true.symm]
          obtain ⟨p⟩ := hreach
          exact hnot ⟨walkInduce {x : V | x ∈ S₀ ∧ c₀ x = false} p (fun x _ => hsub ▸ x.2)⟩
      obtain ⟨c, hc_eq, hfin_false, hfin_true, hfin_nr⟩ := ih hgood' hacyc₁_false hacyc₁_true
      have hunion : S₀ ∪ (u :: L).toFinset = S₁ ∪ L.toFinset := by
        ext x
        simp only [S₁, Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
        tauto
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · intro x hx
        exact (hc_eq x (Finset.mem_insert_of_mem hx)).trans (hc₁_eq x hx)
      · rw [hunion]; exact hfin_false
      · rw [hunion]; exact hfin_true
      · intro a b ha hb hca hcb hnot ha' hb' hca' hcb'
        have hnr1 := hstep_not_reach a b ha hb hca hcb hnot
        have hnr2 := hfin_nr a b (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
          ((hc₁_eq a ha).trans hca) ((hc₁_eq b hb).trans hcb) hnr1
          (hunion ▸ ha') (hunion ▸ hb') hca' hcb'
        intro hreach
        obtain ⟨p⟩ := hreach
        exact hnr2 ⟨walkInduce {x : V | x ∈ S₁ ∪ L.toFinset ∧ c x = false} p
          (fun x _ => ⟨hunion ▸ x.2.1, x.2.2⟩)⟩
theorem exists_forestColoring_of_exists_degree_le_three
    (hconn : G.Connected) (hdeg : ∀ u : V, G.degree u ≤ 4)
    (h3 : ∃ v : V, G.degree v ≤ 3) :
    ∃ c : V → Bool, IsForestColoring G c := by
  let _ := Classical.decEq V
  obtain ⟨v, hv3⟩ := h3
  let d : V → ℕ := fun x => G.dist v x
  let L : List V := sortDesc d Finset.univ
  have hgood : GoodOrder G ∅ L := by
    refine goodOrder_of_forall_split G (fun x _ => hdeg x) (sortDesc_nodup d _)
      (fun _ _ => Finset.notMem_empty _) ?_
    intro l₁ u l₂ heq
    by_cases huv : u = v
    · exact Or.inl (huv ▸ hv3)
    · obtain ⟨w, hadj, hlt⟩ := exists_adj_dist_lt_of_connected hconn huv
      refine Or.inr ⟨w, hadj, Finset.notMem_empty _, fun hwl => ?_⟩
      have hle : d u ≤ d w := dist_le_of_split_sortDesc heq hwl
      dsimp only [d] at hle
      omega
  have hacyc_empty : ∀ b : Bool,
      (G.induce {x : V | x ∈ (∅ : Finset V) ∧ (fun _ => false) x = b}).IsAcyclic := by
    intro b
    have : Subsingleton {x : V | x ∈ (∅ : Finset V) ∧ (fun _ => false) x = b} :=
      ⟨fun ⟨_, hx⟩ _ => (Finset.notMem_empty _ hx.1).elim⟩
    exact IsAcyclic.of_subsingleton
  obtain ⟨c, _, hfalse, htrue, _⟩ :=
    greedy_extend_coloring G hgood (hacyc_empty false) (hacyc_empty true)
  have hLuniv : (∅ : Finset V) ∪ L.toFinset = Finset.univ := by
    ext x
    simp [L, mem_sortDesc]
  refine ⟨c, ?_, ?_⟩
  · have hset : {x : V | x ∈ (∅ : Finset V) ∪ L.toFinset ∧ c x = false} =
        {x : V | c x = false} := by
      ext x; simp [hLuniv]
    rwa [hset] at hfalse
  · have hset : {x : V | x ∈ (∅ : Finset V) ∪ L.toFinset ∧ c x = true} =
        {x : V | c x = true} := by
      ext x; simp [hLuniv]
    rwa [hset] at htrue
end GreedyOrdering
section CutVertex
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
theorem exists_forestColoring_of_cut_vertex
    (hconn : G.Connected) (hdeg : ∀ u : V, G.degree u ≤ 4)
    {x : V} (hcut : ¬ (G.induce {u : V | u ≠ x}).Connected) :
    ∃ c : V → Bool, IsForestColoring G c := by
  let _ := Classical.decEq V
  by_cases hnt : Nontrivial V
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine exists_forestColoring_of_exists_degree_le_three G hconn hdeg ⟨x, ?_⟩
    have : G.degree x = 0 := by
      rw [degree_eq_zero]
      intro y hadj
      exact hadj.ne (Subsingleton.elim x y)
    omega
  have hne_del : Nonempty {u : V | u ≠ x} := by
    obtain ⟨u, hu⟩ := exists_ne x
    exact ⟨⟨u, hu⟩⟩
  let Gx := G.induce {u : V | u ≠ x}
  have hnot_pre : ¬ Gx.Preconnected := fun hpre => hcut ⟨hpre⟩
  unfold Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨u₁, u₂, hu₁₂⟩ := hnot_pre
  let A : Set V := {u : V | ∃ hu : u ≠ x, Gx.Reachable u₁ ⟨u, hu⟩}
  let B : Set V := {u : V | u ≠ x ∧ u ∉ A}
  let SA : Set V := insert x A
  let SB : Set V := insert x B
  have hu₁A : u₁.1 ∈ A := ⟨u₁.2, Reachable.rfl⟩
  have hu₂B : u₂.1 ∈ B := ⟨u₂.2, fun ⟨_, hr⟩ => hu₁₂ hr⟩
  have hxA : x ∉ A := fun ⟨hx, _⟩ => hx rfl
  have hxB : x ∉ B := fun ⟨hx, _⟩ => hx rfl
  have hAB_disj : ∀ u, u ∈ A → u ∈ B → False := fun _ hA hB => hB.2 hA
  have hnoAB : ∀ a ∈ A, ∀ y, G.Adj a y → y ∈ A ∨ y = x := by
    intro a ⟨ha, hra⟩ y hadj
    by_cases hyx : y = x
    · exact Or.inr hyx
    · exact Or.inl ⟨hyx, hra.trans (Adj.reachable (G := Gx) hadj)⟩
  have hnoBA : ∀ b ∈ B, ∀ y, G.Adj b y → y ∈ B ∨ y = x := by
    intro b ⟨hb, hbA⟩ y hadj
    by_cases hyx : y = x
    · exact Or.inr hyx
    · exact Or.inl ⟨hyx, fun ⟨_, hry⟩ => hbA ⟨hb, hry.trans (Adj.reachable (G := Gx) hadj.symm)⟩⟩
  have hconn₁ : (G.induce SA).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨x, Set.mem_insert x A⟩, fun w => ?_⟩
    rcases w.2 with hwx | hwA
    · have : w = ⟨x, Set.mem_insert x A⟩ := Subtype.ext hwx
      rw [this]
    · obtain ⟨p, hp⟩ := hconn.exists_isPath w.1 x
      exact ⟨(walkToInduce SA p (support_path_subset_insert_of_no_edge hnoAB p hp hwA)).reverse⟩
  have hconn₂ : (G.induce SB).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨x, Set.mem_insert x B⟩, fun w => ?_⟩
    rcases w.2 with hwx | hwB
    · have : w = ⟨x, Set.mem_insert x B⟩ := Subtype.ext hwx
      rw [this]
    · obtain ⟨p, hp⟩ := hconn.exists_isPath w.1 x
      exact ⟨(walkToInduce SB p (support_path_subset_insert_of_no_edge hnoBA p hp hwB)).reverse⟩
  have hx_nbr_A : ∃ a ∈ A, G.Adj x a := by
    obtain ⟨p⟩ := hconn₁ ⟨x, Set.mem_insert x A⟩ ⟨u₁.1, Set.mem_insert_of_mem x hu₁A⟩
    have hnn : ¬ p.Nil := Walk.not_nil_of_ne (fun h => u₁.2 (congrArg Subtype.val h).symm)
    have hadj : G.Adj x p.snd.1 := p.adj_snd hnn
    have hsndA : p.snd.1 ∈ A := by
      rcases p.snd.2 with h | h
      · exact (hadj.ne h.symm).elim
      · exact h
    exact ⟨p.snd.1, hsndA, hadj⟩
  have hx_nbr_B : ∃ b ∈ B, G.Adj x b := by
    obtain ⟨p⟩ := hconn₂ ⟨x, Set.mem_insert x B⟩ ⟨u₂.1, Set.mem_insert_of_mem x hu₂B⟩
    have hnn : ¬ p.Nil := Walk.not_nil_of_ne (fun h => u₂.2 (congrArg Subtype.val h).symm)
    have hadj : G.Adj x p.snd.1 := p.adj_snd hnn
    have hsndB : p.snd.1 ∈ B := by
      rcases p.snd.2 with h | h
      · exact (hadj.ne h.symm).elim
      · exact h
    exact ⟨p.snd.1, hsndB, hadj⟩
  let _ : DecidablePred (· ∈ SA) := Classical.decPred _
  let _ : DecidablePred (· ∈ SB) := Classical.decPred _
  let _ : Fintype SA := Subtype.fintype (· ∈ SA)
  let _ : Fintype SB := Subtype.fintype (· ∈ SB)
  obtain ⟨b₀, hb₀B, hxb₀⟩ := hx_nbr_B
  obtain ⟨a₀, ha₀A, hxa₀⟩ := hx_nbr_A
  have hdeg₁_x : (G.induce SA).degree ⟨x, Set.mem_insert x A⟩ ≤ 3 := by
    have hb₀_not : b₀ ∉ SA := by
      intro h; rcases h with rfl | hA
      · exact hxB hb₀B
      · exact hAB_disj b₀ hA hb₀B
    have hlt := degree_induce_add_one_le_of_adj_notMem (G := G)
      (⟨x, Set.mem_insert x A⟩ : SA) hb₀_not hxb₀
    dsimp only at hlt
    have h4 := hdeg x
    omega
  have hdeg₂_x : (G.induce SB).degree ⟨x, Set.mem_insert x B⟩ ≤ 3 := by
    have ha₀_not : a₀ ∉ SB := by
      intro h; rcases h with rfl | hB
      · exact hxA ha₀A
      · exact hAB_disj a₀ ha₀A hB
    have hlt := degree_induce_add_one_le_of_adj_notMem (G := G)
      (⟨x, Set.mem_insert x B⟩ : SB) ha₀_not hxa₀
    dsimp only at hlt
    have h4 := hdeg x
    omega
  obtain ⟨c₁, hc₁⟩ := exists_forestColoring_of_exists_degree_le_three (G.induce SA)
    hconn₁ (fun u => (degree_induce_le u).trans (hdeg u.1)) ⟨⟨x, Set.mem_insert x A⟩, hdeg₁_x⟩
  obtain ⟨c₂_raw, hc₂_raw⟩ := exists_forestColoring_of_exists_degree_le_three (G.induce SB)
    hconn₂ (fun u => (degree_induce_le u).trans (hdeg u.1)) ⟨⟨x, Set.mem_insert x B⟩, hdeg₂_x⟩
  let c₂ : SB → Bool :=
    if c₂_raw ⟨x, Set.mem_insert x B⟩ = c₁ ⟨x, Set.mem_insert x A⟩ then c₂_raw
    else fun u => !c₂_raw u
  have hc₂ : IsForestColoring (G.induce SB) c₂ := by
    dsimp only [c₂]
    split_ifs
    · exact hc₂_raw
    · exact hc₂_raw.not
  have hc_agree : c₂ ⟨x, Set.mem_insert x B⟩ = c₁ ⟨x, Set.mem_insert x A⟩ := by
    dsimp only [c₂]
    split_ifs with h
    · exact h
    · cases h1 : c₁ ⟨x, Set.mem_insert x A⟩ <;> cases h2 : c₂_raw ⟨x, Set.mem_insert x B⟩ <;>
        simp_all
  let c : V → Bool := fun u =>
    if hu : u ∈ SA then c₁ ⟨u, hu⟩
    else c₂ ⟨u, Set.mem_insert_of_mem x ⟨fun h => hu (h ▸ Set.mem_insert x A),
      fun h => hu (Set.mem_insert_of_mem x h)⟩⟩
  have hc_on_A : ∀ u (hu : u ∈ SA), c u = c₁ ⟨u, hu⟩ := fun u hu => dif_pos hu
  have hc_on_B : ∀ u (hu : u ∈ SB), c u = c₂ ⟨u, hu⟩ := by
    intro u hu
    rcases hu with hux | huB
    · subst hux
      rw [hc_on_A u (Set.mem_insert u A), hc_agree]
    · have hnot : u ∉ SA := by
        intro h; rcases h with rfl | huA
        · exact hxB huB
        · exact hAB_disj u huA huB
      simp [c, hnot]
  have hacyc_col : ∀ col : Bool, (G.induce {v : V | c v = col}).IsAcyclic := by
    intro col w p hp
    have hacycA : (G.induce {v : V | v ∈ SA ∧ c v = col}).IsAcyclic := by
      cases col
      · exact isAcyclic_induce_of_subinduce hc_on_A hc₁.1
      · exact isAcyclic_induce_of_subinduce hc_on_A hc₁.2
    have hacycB : (G.induce {v : V | v ∈ SB ∧ c v = col}).IsAcyclic := by
      cases col
      · exact isAcyclic_induce_of_subinduce hc_on_B hc₂.1
      · exact isAcyclic_induce_of_subinduce hc_on_B hc₂.2
    by_cases hsubA : ∀ z ∈ p.support, z.1 ∈ SA
    · exact hacycA (walkInduce {v : V | v ∈ SA ∧ c v = col} p (fun z hz => ⟨hsubA z hz, z.2⟩))
        (isCycle_walkInduce {v : V | v ∈ SA ∧ c v = col} hp _)
    by_cases hsubB : ∀ z ∈ p.support, z.1 ∈ SB
    · exact hacycB (walkInduce {v : V | v ∈ SB ∧ c v = col} p (fun z hz => ⟨hsubB z hz, z.2⟩))
        (isCycle_walkInduce {v : V | v ∈ SB ∧ c v = col} hp _)
    push Not at hsubA hsubB
    obtain ⟨b', hb'_mem, hb'_notA⟩ := hsubA
    obtain ⟨a', ha'_mem, ha'_notB⟩ := hsubB
    have hb'B : b'.1 ∈ B :=
      ⟨fun h => hb'_notA (h ▸ Set.mem_insert x A), fun h => hb'_notA (Set.mem_insert_of_mem x h)⟩
    have ha'A : a'.1 ∈ A := by
      by_cases hax : a'.1 = x
      · exact (ha'_notB (hax ▸ Set.mem_insert x B)).elim
      · by_contra haA
        exact ha'_notB (Set.mem_insert_of_mem x ⟨hax, haA⟩)
    let q := p.rotate a' ha'_mem
    have hq : q.IsCycle := hp.rotate ha'_mem
    have hb'_q : b' ∈ q.support := (Walk.mem_support_rotate_iff p a' ha'_mem).mpr hb'_mem
    let q₁ := q.takeUntil b' hb'_q
    let q₂ := q.dropUntil b' hb'_q
    have hspec : q₁.append q₂ = q := q.take_spec hb'_q
    have hits_x : ∀ {s t : {v : V | c v = col}} (r : (G.induce {v : V | c v = col}).Walk s t),
        s.1 ∈ A → t.1 ∈ B → ∃ z ∈ r.support, z.1 = x := by
      intro s t r
      induction r with
      | nil =>
          intro hs ht
          exact (hAB_disj _ hs ht).elim
      | @cons s s' t hadj r ih =>
          intro hs ht
          rcases hnoAB s.1 hs s'.1 hadj with hs'A | hs'x
          · obtain ⟨z, hz, hzx⟩ := ih hs'A ht
            exact ⟨z, List.mem_cons_of_mem _ hz, hzx⟩
          · exact ⟨s', List.mem_cons_of_mem _ r.start_mem_support, hs'x⟩
    obtain ⟨z₁, hz₁_mem, hz₁x⟩ := hits_x q₁ ha'A hb'B
    obtain ⟨z₂, hz₂_rev, hz₂x⟩ := hits_x q₂.reverse ha'A hb'B
    have hz₂_mem : z₂ ∈ q₂.support := by
      rw [Walk.support_reverse, List.mem_reverse] at hz₂_rev
      exact hz₂_rev
    have hz_eq : z₁ = z₂ := Subtype.ext (hz₁x.trans hz₂x.symm)
    have hz₁_ne_a' : z₁ ≠ a' := fun h => hxA (hz₁x ▸ h ▸ ha'A)
    have hz₂_ne_b' : z₂ ≠ b' := fun h => hxB (hz₂x ▸ h ▸ hb'B)
    have hz₁_tail : z₁ ∈ q₁.support.tail := by
      have hne : q₁.support ≠ [] := q₁.support_ne_nil
      have hcons := List.cons_head_tail hne
      have hhead : q₁.support.head hne = a' := q₁.head_support
      rw [← hcons, hhead, List.mem_cons] at hz₁_mem
      exact hz₁_mem.resolve_left hz₁_ne_a'
    have hz₂_tail : z₂ ∈ q₂.support.tail := by
      have hne : q₂.support ≠ [] := q₂.support_ne_nil
      have hcons := List.cons_head_tail hne
      have hhead : q₂.support.head hne = b' := q₂.head_support
      rw [← hcons, hhead, List.mem_cons] at hz₂_mem
      exact hz₂_mem.resolve_left hz₂_ne_b'
    have hnodup : (q₁.support.tail ++ q₂.support.tail).Nodup := by
      rw [← Walk.tail_support_append, hspec]
      exact hq.support_nodup
    exact (List.nodup_append.mp hnodup).2.2 z₁ hz₁_tail z₂ hz₂_tail hz_eq
  exact ⟨c, hacyc_col false, hacyc_col true⟩
end CutVertex
section CherryLemma
variable {W : Type*}
def IsSepPair (H : SimpleGraph W) (c : W) (S : Finset W) : Prop :=
  S.Nonempty ∧ c ∉ S ∧ (∃ z : W, z ∉ S ∧ z ≠ c) ∧
    ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S ∨ y = c
lemma not_connected_induce_ne_of_isSepPair {H : SimpleGraph W} {c : W} {S : Finset W}
    (hsep : IsSepPair H c S) :
    ¬ (H.induce {x : W | x ≠ c}).Connected := by
  intro hconn
  obtain ⟨s, hs⟩ := hsep.1
  obtain ⟨z, hzS, hzc⟩ := hsep.2.2.1
  have hsc : s ≠ c := fun h => hsep.2.1 (h ▸ hs)
  obtain ⟨p⟩ := hconn ⟨s, hsc⟩ ⟨z, hzc⟩
  have hc_mem : c ∈ (walkFromInduce p).support := mem_support_of_walk_leaving
    (A := (S : Set W)) (fun a ha y hadj => hsep.2.2.2 a ha y hadj) (walkFromInduce p) hs hzS
  rw [support_walkFromInduce, List.mem_map] at hc_mem
  obtain ⟨u, _, huc⟩ := hc_mem
  exact u.2 huc
lemma reachable_exterior_of_isSepPair {H : SimpleGraph W} (hconn : H.Connected)
    {c : W} {S : Finset W} (hsep : IsSepPair H c S) {z : W} (hz : z ∉ S) :
    (H.induce {x : W | x ∉ S}).Reachable ⟨z, hz⟩ ⟨c, hsep.2.1⟩ := by
  obtain ⟨p, hp⟩ := hconn.exists_isPath z c
  have havoid := path_avoids_sep (A := (S : Set W))
    (fun a ha y hadj => hsep.2.2.2 a ha y hadj) p hp hz hsep.2.1
  exact ⟨walkToInduce {x : W | x ∉ S} p havoid⟩
lemma exists_minimal_sepPair [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (hconn : H.Connected) {c₀ : W} {S₀ : Finset W} (hsep₀ : IsSepPair H c₀ S₀) :
    ∃ c S, IsSepPair H c S ∧ S ⊆ S₀ ∧ ∀ a ∈ S, (H.induce {x : W | x ≠ a}).Connected := by
  let _ : DecidablePred (fun p : W × Finset W => IsSepPair H p.1 p.2 ∧ p.2 ⊆ S₀) :=
    Classical.decPred _
  let P : Finset (W × Finset W) :=
    Finset.univ.filter (fun p => IsSepPair H p.1 p.2 ∧ p.2 ⊆ S₀)
  have hPne : P.Nonempty := ⟨(c₀, S₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsep₀, subset_rfl⟩⟩
  obtain ⟨⟨c, S⟩, hmem, hmin⟩ := Finset.exists_min_image P (fun p => p.2.card) hPne
  obtain ⟨hsep, hsub₀⟩ := (Finset.mem_filter.mp hmem).2
  refine ⟨c, S, hsep, hsub₀, fun a ha => ?_⟩
  by_contra hnotconn
  have hca : c ≠ a := fun h => hsep.2.1 (h ▸ ha)
  have hne_a : Nonempty {x : W | x ≠ a} := ⟨⟨c, hca⟩⟩
  let Ha := H.induce {x : W | x ≠ a}
  have hnot_pre : ¬ Ha.Preconnected := fun hpre => hnotconn ⟨hpre⟩
  unfold Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨u₁, u₂, hu₁₂⟩ := hnot_pre
  let c' : {x : W | x ≠ a} := ⟨c, hca⟩
  have hex : ∃ x₀ : {x : W | x ≠ a}, ¬ Ha.Reachable c' x₀ := by
    by_cases h1 : Ha.Reachable c' u₁
    · exact ⟨u₂, fun h2 => hu₁₂ (h1.symm.trans h2)⟩
    · exact ⟨u₁, h1⟩
  obtain ⟨x₀, hx₀⟩ := hex
  let _ : DecidablePred (fun y : W => ∃ hy : y ≠ a, Ha.Reachable x₀ ⟨y, hy⟩) := Classical.decPred _
  let S' : Finset W := Finset.univ.filter (fun y => ∃ hy : y ≠ a, Ha.Reachable x₀ ⟨y, hy⟩)
  have hS'_ne : S'.Nonempty := ⟨x₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀.2, Reachable.rfl⟩⟩
  have ha_not : a ∉ S' := by
    intro h
    obtain ⟨hne, _⟩ := (Finset.mem_filter.mp h).2
    exact hne rfl
  have hc_not : c ∉ S' := by
    intro h
    obtain ⟨_, hr⟩ := (Finset.mem_filter.mp h).2
    exact hx₀ hr.symm
  have hS'_no : ∀ x ∈ S', ∀ y, H.Adj x y → y ∈ S' ∨ y = a := by
    intro x hx y hadj
    by_cases hya : y = a
    · exact Or.inr hya
    · left
      obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hya, hr.trans (Adj.reachable (G := Ha) hadj)⟩
  have hS'_sub_S : S' ⊆ S := by
    intro y hy
    by_contra hyS
    obtain ⟨hyne, hrx⟩ := (Finset.mem_filter.mp hy).2
    have hrext := reachable_exterior_of_isSepPair hconn hsep hyS
    have hrc : Ha.Reachable ⟨y, hyne⟩ c' := by
      obtain ⟨p⟩ := hrext
      exact ⟨walkInduce {x : W | x ≠ a} p (fun z _ hza => z.2 (hza ▸ ha))⟩
    exact hx₀ (hrx.trans hrc).symm
  have hsep' : IsSepPair H a S' := ⟨hS'_ne, ha_not, ⟨c, hc_not, hca⟩, hS'_no⟩
  have hmem' : (a, S') ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsep', hS'_sub_S.trans hsub₀⟩
  have hle : S.card ≤ S'.card := hmin (a, S') hmem'
  have hlt : S'.card < S.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS'_sub_S, fun heq => ha_not (heq ▸ ha)⟩)
  omega
theorem exists_good_cherry_of_two_connected {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected)
    (h2conn : ∀ x : V, (G.induce {u : V | u ≠ x}).Connected)
    (hdeg3 : ∀ u : V, 3 ≤ G.degree u)
    (hnotTop : G ≠ ⊤) :
    ∃ v a b : V, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ ¬ G.Adj a b ∧
      (G.induce {u : V | u ≠ a ∧ u ≠ b}).Connected := by
  let _ := Classical.decEq V
  by_cases h3conn : ∀ u v : V, u ≠ v → (G.induce {w : V | w ≠ u ∧ w ≠ v}).Connected
  · have hex : ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y := by
      by_contra hall
      push Not at hall
      exact hnotTop (G.eq_top_iff_forall_ne_adj.mpr hall)
    obtain ⟨x, y, hxy, hnadj⟩ := hex
    have hlt : 1 < G.dist x y := hconn.one_lt_dist_of_ne_of_not_adj hxy hnadj
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
    obtain ⟨a, v, b, hav, hvb, hnab, hne⟩ := Walk.exists_adj_adj_not_adj_ne hp hlt
    exact ⟨v, a, b, hav.symm, hvb, hne, hnab, h3conn a b hne⟩
  · push Not at h3conn
    obtain ⟨v, w, hvw, hcut2⟩ := h3conn
    let H := G.induce {u : V | u ≠ v}
    have hHconn : H.Connected := h2conn v
    let w' : {u : V | u ≠ v} := ⟨w, hvw.symm⟩
    let Hw := H.induce {x : {u : V | u ≠ v} | x ≠ w'}
    have hHw_not_conn : ¬ Hw.Connected := by
      let e : Hw ≃g G.induce {u : V | u ≠ v ∧ u ≠ w} :=
        { toFun := fun z => ⟨z.1.1, z.1.2, fun h => z.2 (Subtype.ext h)⟩
          invFun := fun z => ⟨⟨z.1, z.2.1⟩, fun h => z.2.2 (congrArg Subtype.val h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact fun h => hcut2 (e.connected_iff.mp h)
    have hHw_ne : Nonempty {x : {u : V | u ≠ v} | x ≠ w'} := by
      have hcard : 3 ≤ (G.neighborFinset v).card := by
        rw [card_neighborFinset_eq_degree]; exact hdeg3 v
      have hsub : ¬ G.neighborFinset v ⊆ {w} := by
        intro h
        have hle := Finset.card_le_card h
        rw [Finset.card_singleton] at hle
        omega
      obtain ⟨z, hzN, hzw⟩ := Finset.not_subset.mp hsub
      have hzv : z ≠ v := ((mem_neighborFinset G v z).mp hzN).ne.symm
      exact ⟨⟨⟨z, hzv⟩, fun h => hzw (Finset.mem_singleton.mpr (congrArg Subtype.val h))⟩⟩
    have hHw_not_pre : ¬ Hw.Preconnected := fun hpre => hHw_not_conn ⟨hpre⟩
    unfold Preconnected at hHw_not_pre
    push Not at hHw_not_pre
    obtain ⟨u₁, u₂, hu₁₂⟩ := hHw_not_pre
    let _ : DecidablePred (fun x : {u : V | u ≠ v} => ∃ hx : x ≠ w', Hw.Reachable u₁ ⟨x, hx⟩) :=
      Classical.decPred _
    let S₀ : Finset {u : V | u ≠ v} :=
      Finset.univ.filter (fun x => ∃ hx : x ≠ w', Hw.Reachable u₁ ⟨x, hx⟩)
    let R₀ : Finset {u : V | u ≠ v} := Finset.univ.filter (fun x => x ≠ w' ∧ x ∉ S₀)
    have hu₁S₀ : u₁.1 ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁.2, Reachable.rfl⟩
    have hu₂R₀ : u₂.1 ∈ R₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₂.2, fun h => ?_⟩
      obtain ⟨_, hr⟩ := (Finset.mem_filter.mp h).2
      exact hu₁₂ hr
    have hsepS₀ : IsSepPair H w' S₀ := by
      refine ⟨⟨u₁.1, hu₁S₀⟩, ?_, ⟨u₂.1, (Finset.mem_filter.mp hu₂R₀).2.2, u₂.2⟩, ?_⟩
      · intro hw; exact (Finset.mem_filter.mp hw).2.1 rfl
      · intro x hx y hadj
        by_cases hyw : y = w'
        · exact Or.inr hyw
        · left
          obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyw, hr.trans (Adj.reachable (G := Hw) hadj)⟩
    have hsepR₀ : IsSepPair H w' R₀ := by
      refine ⟨⟨u₂.1, hu₂R₀⟩, ?_, ⟨u₁.1, fun h => (Finset.mem_filter.mp h).2.2 hu₁S₀, u₁.2⟩, ?_⟩
      · intro hw; exact (Finset.mem_filter.mp hw).2.1 rfl
      · intro x hx y hadj
        by_cases hyw : y = w'
        · exact Or.inr hyw
        · left
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyw, fun hyS => ?_⟩
          obtain ⟨_, hry⟩ := (Finset.mem_filter.mp hyS).2
          have hxS : x ∈ S₀ := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1,
              hry.trans (Adj.reachable (G := Hw) hadj.symm)⟩
          exact (Finset.mem_filter.mp hx).2.2 hxS
    have hdisj₀ : Disjoint S₀ R₀ := by
      rw [Finset.disjoint_left]
      intro x hxS hxR
      exact (Finset.mem_filter.mp hxR).2.2 hxS
    obtain ⟨c₁, S₁, hsep₁, hsub₁, hmin₁⟩ := exists_minimal_sepPair hHconn hsepS₀
    obtain ⟨c₂, S₂, hsep₂, hsub₂, hmin₂⟩ := exists_minimal_sepPair hHconn hsepR₀
    have hdisj : Disjoint S₁ S₂ := hdisj₀.mono hsub₁ hsub₂
    have hc₂_not_S₁ : c₂ ∉ S₁ := fun h => not_connected_induce_ne_of_isSepPair hsep₂ (hmin₁ c₂ h)
    have hc₁_not_S₂ : c₁ ∉ S₂ := fun h => not_connected_induce_ne_of_isSepPair hsep₁ (hmin₂ c₁ h)
    have hv_nbr : ∀ c S, IsSepPair H c S → ∃ a ∈ S, G.Adj v a.1 := by
      intro c S hsep
      by_contra hno
      push Not at hno
      obtain ⟨s, hs⟩ := hsep.1
      have hsc : s.1 ≠ c.1 := fun h => hsep.2.1 (Subtype.ext h ▸ hs)
      have hvc : v ≠ c.1 := c.2.symm
      obtain ⟨p⟩ := h2conn c.1 ⟨s.1, hsc⟩ ⟨v, hvc⟩
      let SV : Set V := Subtype.val '' (S : Set {u : V | u ≠ v})
      have hsSV : s.1 ∈ SV := ⟨s, hs, rfl⟩
      have hvSV : v ∉ SV := by
        rintro ⟨x, _, hxv⟩
        exact x.2 hxv
      have hnoSV : ∀ a ∈ SV, ∀ y, G.Adj a y → y ∈ SV ∨ y = c.1 := by
        rintro _ ⟨x, hxS, rfl⟩ y hadj
        by_cases hyv : y = v
        · exact (hno x hxS (hyv ▸ hadj.symm)).elim
        · rcases hsep.2.2.2 x hxS ⟨y, hyv⟩ hadj with hyS | hyc
          · exact Or.inl ⟨⟨y, hyv⟩, hyS, rfl⟩
          · exact Or.inr (congrArg Subtype.val hyc)
      have hc_mem : c.1 ∈ (walkFromInduce p).support :=
        mem_support_of_walk_leaving hnoSV (walkFromInduce p) hsSV hvSV
      rw [support_walkFromInduce, List.mem_map] at hc_mem
      obtain ⟨z, _, hzc⟩ := hc_mem
      exact z.2 hzc
    obtain ⟨a, haS₁, hva⟩ := hv_nbr c₁ S₁ hsep₁
    obtain ⟨b, hbS₂, hvb⟩ := hv_nbr c₂ S₂ hsep₂
    have hab_ne : a.1 ≠ b.1 := fun h =>
      Finset.disjoint_left.mp hdisj haS₁ (Subtype.ext h.symm ▸ hbS₂)
    have hab_nadj : ¬ G.Adj a.1 b.1 := by
      intro hadj
      rcases hsep₁.2.2.2 a haS₁ b hadj with hbS₁ | rfl
      · exact Finset.disjoint_left.mp hdisj hbS₁ hbS₂
      · exact hc₁_not_S₂ hbS₂
    refine ⟨v, a.1, b.1, hva, hvb, hab_ne, hab_nadj, ?_⟩
    let Sab : Set V := {u : V | u ≠ a.1 ∧ u ≠ b.1}
    let Gab := G.induce Sab
    have hc₁_in : c₁.1 ∈ Sab :=
      ⟨fun h => hsep₁.2.1 (Subtype.ext h ▸ haS₁),
       fun h => hc₁_not_S₂ (Subtype.ext h ▸ hbS₂)⟩
    have hc₂_in : c₂.1 ∈ Sab :=
      ⟨fun h => hc₂_not_S₁ (Subtype.ext h ▸ haS₁),
       fun h => hsep₂.2.1 (Subtype.ext h ▸ hbS₂)⟩
    let c₁' : Sab := ⟨c₁.1, hc₁_in⟩
    let c₂' : Sab := ⟨c₂.1, hc₂_in⟩
    have hM_reach : ∀ (z : {u : V | u ≠ v}) (hz₁ : z ∉ S₁) (hz₂ : z ∉ S₂),
        Gab.Reachable ⟨z.1, fun h => hz₁ (Subtype.ext h ▸ haS₁),
          fun h => hz₂ (Subtype.ext h ▸ hbS₂)⟩ c₁' := by
      intro z hz₁ hz₂
      obtain ⟨p, hp⟩ := hHconn.exists_isPath z c₁
      have hav₁ := path_avoids_sep (A := (S₁ : Set {u : V | u ≠ v}))
        (fun x hx y hadj => hsep₁.2.2.2 x hx y hadj) p hp hz₁ hsep₁.2.1
      have hav₂ := path_avoids_sep (A := (S₂ : Set {u : V | u ≠ v}))
        (fun x hx y hadj => hsep₂.2.2.2 x hx y hadj) p hp hz₂ hc₁_not_S₂
      exact ⟨walkInduce Sab p (fun x hx =>
        ⟨fun h => hav₁ x hx (Subtype.ext h ▸ haS₁),
         fun h => hav₂ x hx (Subtype.ext h ▸ hbS₂)⟩)⟩
    have hc₂_reach : Gab.Reachable c₂' c₁' := hM_reach c₂ hc₂_not_S₁ hsep₂.2.1
    have hS₁_reach : ∀ (x : {u : V | u ≠ v}) (hxS : x ∈ S₁) (hxa : x ≠ a),
        Gab.Reachable ⟨x.1, fun h => hxa (Subtype.ext h),
          fun h => Finset.disjoint_left.mp hdisj hxS (Subtype.ext h ▸ hbS₂)⟩ c₁' := by
      intro x hxS hxa
      have hc₁a : c₁ ≠ a := fun h => hsep₁.2.1 (h ▸ haS₁)
      obtain ⟨p, hp⟩ := (hmin₁ a haS₁).exists_isPath ⟨x, hxa⟩ ⟨c₁, hc₁a⟩
      let q : H.Walk x c₁ := walkFromInduce p
      have hq_path : q.IsPath := isPath_walkFromInduce hp
      have hq_sub := support_path_subset_insert_of_no_edge (A := (S₁ : Set {u : V | u ≠ v}))
        (fun s hs y hadj => hsep₁.2.2.2 s hs y hadj) q hq_path hxS
      have hq_good : ∀ y ∈ q.support, y.1 ∈ Sab := by
        intro y hy
        constructor
        · intro hya
          dsimp only [q] at hy
          rw [support_walkFromInduce, List.mem_map] at hy
          obtain ⟨z, _, rfl⟩ := hy
          exact z.2 (Subtype.ext hya)
        · intro hyb
          rcases hq_sub y hy with hyc | hyS₁
          · exact hc₁_not_S₂ (hyc ▸ Subtype.ext hyb ▸ hbS₂)
          · exact Finset.disjoint_left.mp hdisj hyS₁ (Subtype.ext hyb ▸ hbS₂)
      exact ⟨walkInduce Sab q hq_good⟩
    have hS₂_reach : ∀ (x : {u : V | u ≠ v}) (hxS : x ∈ S₂) (hxb : x ≠ b),
        Gab.Reachable ⟨x.1, fun h => Finset.disjoint_left.mp hdisj (Subtype.ext h ▸ haS₁) hxS,
          fun h => hxb (Subtype.ext h)⟩ c₂' := by
      intro x hxS hxb
      have hc₂b : c₂ ≠ b := fun h => hsep₂.2.1 (h ▸ hbS₂)
      obtain ⟨p, hp⟩ := (hmin₂ b hbS₂).exists_isPath ⟨x, hxb⟩ ⟨c₂, hc₂b⟩
      let q : H.Walk x c₂ := walkFromInduce p
      have hq_path : q.IsPath := isPath_walkFromInduce hp
      have hq_sub := support_path_subset_insert_of_no_edge (A := (S₂ : Set {u : V | u ≠ v}))
        (fun s hs y hadj => hsep₂.2.2.2 s hs y hadj) q hq_path hxS
      have hq_good : ∀ y ∈ q.support, y.1 ∈ Sab := by
        intro y hy
        constructor
        · intro hya
          rcases hq_sub y hy with hyc | hyS₂
          · exact hc₂_not_S₁ (hyc ▸ Subtype.ext hya ▸ haS₁)
          · exact Finset.disjoint_left.mp hdisj (Subtype.ext hya ▸ haS₁) hyS₂
        · intro hyb
          dsimp only [q] at hy
          rw [support_walkFromInduce, List.mem_map] at hy
          obtain ⟨z, _, rfl⟩ := hy
          exact z.2 (Subtype.ext hyb)
      exact ⟨walkInduce Sab q hq_good⟩
    have hH_all_reach : ∀ z : Sab, z.1 ≠ v → Gab.Reachable z c₁' := by
      intro z hzv
      let zH : {u : V | u ≠ v} := ⟨z.1, hzv⟩
      by_cases hz₁ : zH ∈ S₁
      · exact hS₁_reach zH hz₁ (fun h => z.2.1 (congrArg Subtype.val h))
      · by_cases hz₂ : zH ∈ S₂
        · exact (hS₂_reach zH hz₂ (fun h => z.2.2 (congrArg Subtype.val h))).trans hc₂_reach
        · exact hM_reach zH hz₁ hz₂
    rw [connected_iff_exists_forall_reachable]
    refine ⟨c₁', fun z => ?_⟩
    by_cases hzv : z.1 = v
    · have hcard : 3 ≤ (G.neighborFinset v).card := by
        rw [card_neighborFinset_eq_degree]; exact hdeg3 v
      have hsub : ¬ G.neighborFinset v ⊆ {a.1, b.1} := by
        intro h
        have h1 := Finset.card_le_card h
        have h2 : ({a.1, b.1} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨y, hyN, hyab⟩ := Finset.not_subset.mp hsub
      have hvy : G.Adj v y := (mem_neighborFinset G v y).mp hyN
      have hy_in : y ∈ Sab := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyab
        exact hyab
      have hyv : y ≠ v := hvy.ne.symm
      have hzy : Gab.Adj z ⟨y, hy_in⟩ := show G.Adj z.1 y by rw [hzv]; exact hvy
      exact (hH_all_reach ⟨y, hy_in⟩ hyv).symm.trans hzy.symm.reachable
    · exact (hH_all_reach z hzv).symm
end CherryLemma
section MainTheorems
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
theorem exists_forestColoring_of_good_cherry
    (hdeg : ∀ u : V, G.degree u ≤ 4)
    {v a b : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hab_ne : a ≠ b) (hab_nadj : ¬ G.Adj a b)
    (hconn' : (G.induce {u : V | u ≠ a ∧ u ≠ b}).Connected) :
    ∃ c : V → Bool, IsForestColoring G c := by
  let _ := Classical.decEq V
  let G' := G.induce {u : V | u ≠ a ∧ u ≠ b}
  have hv_in : v ≠ a ∧ v ≠ b := ⟨hva.ne, hvb.ne⟩
  let v' : {u : V | u ≠ a ∧ u ≠ b} := ⟨v, hv_in⟩
  let d : V → ℕ := fun u =>
    if hu : u ≠ a ∧ u ≠ b then G'.dist v' ⟨u, hu⟩ else 0
  let S₀ : Finset V := {a, b}
  let midSet : Finset V := Finset.univ.filter (fun u => u ≠ a ∧ u ≠ b ∧ u ≠ v)
  let L : List V := sortDesc d midSet
  have hgood : GoodOrder G S₀ L := by
    refine goodOrder_of_forall_split G (fun x _ => hdeg x) (sortDesc_nodup d midSet) ?_ ?_
    · intro x hx
      have hxm := (mem_sortDesc d midSet).mp hx
      simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxm
      simp [S₀, hxm.1, hxm.2.1]
    · intro l₁ u l₂ heq
      have huL : u ∈ sortDesc d midSet := by
        change u ∈ L
        rw [heq]
        simp
      have hum : u ∈ midSet := (mem_sortDesc d midSet).mp huL
      simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and] at hum
      have hu_in : u ≠ a ∧ u ≠ b := ⟨hum.1, hum.2.1⟩
      have hu_ne_v' : (⟨u, hu_in⟩ : {x : V | x ≠ a ∧ x ≠ b}) ≠ v' :=
        fun h => hum.2.2 (congrArg Subtype.val h)
      obtain ⟨w', hadj', hlt'⟩ := exists_adj_dist_lt_of_connected hconn' hu_ne_v'
      refine Or.inr ⟨w'.1, hadj', ?_, fun hwl => ?_⟩
      · simp [S₀, w'.2.1, w'.2.2]
      · have hle : d u ≤ d w'.1 := dist_le_of_split_sortDesc heq hwl
        have hdu : d u = (G.induce {u : V | u ≠ a ∧ u ≠ b}).dist v' ⟨u, hu_in⟩ := dif_pos hu_in
        have hdw : d w'.1 = (G.induce {u : V | u ≠ a ∧ u ≠ b}).dist v' w' := dif_pos w'.2
        omega
  let c₀ : V → Bool := fun _ => false
  have hacyc₀_false : (G.induce {x : V | x ∈ S₀ ∧ c₀ x = false}).IsAcyclic := by
    refine IsAcyclic.of_card_le_two ?_
    have hsub : {x : V | x ∈ S₀ ∧ c₀ x = false} ⊆ ({a, b} : Set V) := by
      intro x hx; simpa [S₀] using hx.1
    calc
      ENat.card {x : V | x ∈ S₀ ∧ c₀ x = false}
        ≤ ENat.card ({a, b} : Set V) :=
            ENat.card_le_card_of_injective (Set.inclusion_injective hsub)
      _ ≤ 2 := by
            have : ({a, b} : Set V) = (({a, b} : Finset V) : Set V) := by simp
            rw [this, ENat.card_coe_set_eq]
            exact_mod_cast (Finset.card_le_two : ({a, b} : Finset V).card ≤ 2)
  have hacyc₀_true : (G.induce {x : V | x ∈ S₀ ∧ c₀ x = true}).IsAcyclic := by
    have : Subsingleton {x : V | x ∈ S₀ ∧ c₀ x = true} :=
      ⟨fun ⟨_, hx⟩ _ => (Bool.false_ne_true hx.2).elim⟩
    exact IsAcyclic.of_subsingleton
  have haS₀ : a ∈ S₀ := Finset.mem_insert_self a {b}
  have hbS₀ : b ∈ S₀ := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hab_not_reach₀ :
      ¬ (G.induce {x : V | x ∈ S₀ ∧ c₀ x = false}).Reachable ⟨a, haS₀, rfl⟩ ⟨b, hbS₀, rfl⟩ := by
    rintro ⟨p⟩
    cases p with
    | nil => exact hab_ne rfl
    | @cons _ y _ hadj _ =>
        have hy : y.1 = a ∨ y.1 = b := by simpa [S₀] using y.2.1
        rcases hy with hya | hyb
        · exact hadj.ne (Subtype.ext hya.symm)
        · exact hab_nadj (hyb ▸ hadj)
  obtain ⟨c, hc_eq, hfalse_S, htrue_S, hnr_S⟩ :=
    greedy_extend_coloring G hgood hacyc₀_false hacyc₀_true
  let S : Finset V := S₀ ∪ L.toFinset
  have hS_eq : S = Finset.univ.erase v := by
    ext x
    simp only [S, S₀, L, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      List.mem_toFinset, mem_sortDesc, midSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    by_cases hxa : x = a
    · subst hxa; simp [hv_in.1.symm]
    · by_cases hxb : x = b
      · subst hxb; simp [hv_in.2.symm]
      · simp [hxa, hxb]
  have hv_not_S : v ∉ S := by rw [hS_eq]; exact Finset.notMem_erase v _
  have hca : c a = false := hc_eq a haS₀
  have hcb : c b = false := hc_eq b hbS₀
  have haS : a ∈ S := Finset.mem_union_left _ haS₀
  have hbS : b ∈ S := Finset.mem_union_left _ hbS₀
  have hab_not_reach :
      ¬ (G.induce {x : V | x ∈ S ∧ c x = false}).Reachable ⟨a, haS, hca⟩ ⟨b, hbS, hcb⟩ :=
    hnr_S a b haS₀ hbS₀ rfl rfl hab_not_reach₀ haS hbS hca hcb
  let N₀ := S.filter (fun x => G.Adj v x ∧ c x = false)
  let N₁ := S.filter (fun x => G.Adj v x ∧ c x = true)
  have hN_card : N₀.card + N₁.card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint]
    · have hsub : N₀ ∪ N₁ ⊆ G.neighborFinset v := by
        intro x hx
        simp only [N₀, N₁, Finset.mem_union, Finset.mem_filter, mem_neighborFinset] at hx ⊢
        rcases hx with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h
      exact (Finset.card_le_card hsub).trans (by simpa [card_neighborFinset_eq_degree] using hdeg v)
    · rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [N₀, N₁, Finset.mem_filter] at hx0 hx1
      exact Bool.false_ne_true (hx0.2.2.symm.trans hx1.2.2)
  have haN₀ : a ∈ N₀ := Finset.mem_filter.mpr ⟨haS, hva, hca⟩
  have hbN₀ : b ∈ N₀ := Finset.mem_filter.mpr ⟨hbS, hvb, hcb⟩
  have hN₀_ge : 2 ≤ N₀.card := by
    have hsub : ({a, b} : Finset V) ⊆ N₀ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpair : ({a, b} : Finset V).card = 2 := Finset.card_pair hab_ne
    exact hpair ▸ Finset.card_le_card hsub
  by_cases h1 : N₁.card ≤ 1
  · let c' := Function.update c v true
    have hfalse_eq : {x : V | c' x = false} = {x : V | x ∈ S ∧ c x = false} := by
      ext x
      by_cases hxv : x = v
      · subst hxv; simp [c', hv_not_S]
      · have hxS : x ∈ S := by rw [hS_eq]; exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩
        simp [c', hxv, hxS]
    have htrue_eq : {x : V | c' x = true} = insert v {x : V | x ∈ S ∧ c x = true} := by
      ext x
      by_cases hxv : x = v
      · subst hxv; simp [c']
      · have hxS : x ∈ S := by rw [hS_eq]; exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩
        simp [c', hxv, hxS]
    refine ⟨c', ?_, ?_⟩
    · rw [hfalse_eq]; exact hfalse_S
    · rw [htrue_eq]
      refine isAcyclic_induce_insert_of_unique_adj htrue_S ?_
      intro x hx y hy hvx hvy
      exact Finset.card_le_one.mp h1 x (Finset.mem_filter.mpr ⟨hx.1, hvx, hx.2⟩)
        y (Finset.mem_filter.mpr ⟨hy.1, hvy, hy.2⟩)
  · have hN₀_eq : N₀ = {a, b} := by
      have hsub : ({a, b} : Finset V) ⊆ N₀ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hpair : ({a, b} : Finset V).card = 2 := Finset.card_pair hab_ne
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    let c' := Function.update c v false
    have hfalse_eq : {x : V | c' x = false} = insert v {x : V | x ∈ S ∧ c x = false} := by
      ext x
      by_cases hxv : x = v
      · subst hxv; simp [c']
      · have hxS : x ∈ S := by rw [hS_eq]; exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩
        simp [c', hxv, hxS]
    have htrue_eq : {x : V | c' x = true} = {x : V | x ∈ S ∧ c x = true} := by
      ext x
      by_cases hxv : x = v
      · subst hxv; simp [c', hv_not_S]
      · have hxS : x ∈ S := by rw [hS_eq]; exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩
        simp [c', hxv, hxS]
    refine ⟨c', ?_, ?_⟩
    · rw [hfalse_eq]
      refine isAcyclic_induce_insert_of_not_reachable hfalse_S ?_
      intro x hx y hy hvx hvy hxy
      have hxmem : x ∈ ({a, b} : Finset V) := hN₀_eq ▸ Finset.mem_filter.mpr ⟨hx.1, hvx, hx.2⟩
      have hymem : y ∈ ({a, b} : Finset V) := hN₀_eq ▸ Finset.mem_filter.mpr ⟨hy.1, hvy, hy.2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem hymem
      rcases hxmem with rfl | rfl <;> rcases hymem with rfl | rfl
      · exact (hxy rfl).elim
      · exact hab_not_reach
      · exact fun h => hab_not_reach h.symm
      · exact (hxy rfl).elim
    · rw [htrue_eq]; exact htrue_S
theorem exists_forestColoring_of_connected_degree_le_four
    (hconn : G.Connected) (hdeg : ∀ u : V, G.degree u ≤ 4)
    (hnotK5 : ¬ (Fintype.card V = 5 ∧ G = ⊤)) :
    ∃ c : V → Bool, IsForestColoring G c := by
  by_cases h3 : ∃ v : V, G.degree v ≤ 3
  · exact exists_forestColoring_of_exists_degree_le_three G hconn hdeg h3
  push Not at h3
  have hreg : ∀ u : V, G.degree u = 4 := fun u => le_antisymm (hdeg u) (h3 u)
  have hnotTop : G ≠ ⊤ := by
    intro htop
    apply hnotK5
    refine ⟨?_, htop⟩
    let _ := Classical.decEq V
    obtain ⟨v⟩ := hconn.nonempty
    have hnbr : G.neighborFinset v = Finset.univ.erase v := by
      ext u
      simp [mem_neighborFinset, htop, ne_comm]
    have hcard : (G.neighborFinset v).card + 1 = Fintype.card V := by
      rw [hnbr, Finset.card_erase_add_one (Finset.mem_univ v), Finset.card_univ]
    rw [card_neighborFinset_eq_degree, hreg v] at hcard
    omega
  by_cases h2conn : ∀ x : V, (G.induce {u : V | u ≠ x}).Connected
  · obtain ⟨v, a, b, hva, hvb, hab_ne, hab_nadj, hconn'⟩ :=
      exists_good_cherry_of_two_connected G hconn h2conn (fun u => by have := hreg u; omega) hnotTop
    exact exists_forestColoring_of_good_cherry G hdeg hva hvb hab_ne hab_nadj hconn'
  · push Not at h2conn
    obtain ⟨x, hcut⟩ := h2conn
    exact exists_forestColoring_of_cut_vertex G hconn hdeg hcut
theorem exists_forestColoring_of_degree_le_four_of_cliqueFree_five
    (hdeg : ∀ u : V, G.degree u ≤ 4) (hK5 : G.CliqueFree 5) :
    ∃ c : V → Bool, IsForestColoring G c := by
  let _ := Classical.decEq V
  have hcomp : ∀ C : G.ConnectedComponent, ∃ cC : C → Bool, IsForestColoring C.toSimpleGraph cC := by
    intro C
    let _ : DecidablePred (· ∈ C.supp) := Classical.decPred _
    let _ : DecidableRel C.toSimpleGraph.Adj := fun u w => inferInstanceAs (Decidable (G.Adj u.1 w.1))
    have hconnC : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
    have hdegC : ∀ u : C, C.toSimpleGraph.degree u ≤ 4 := fun u =>
      (degree_induce_le (G := G) (s := C.supp) u).trans (hdeg u.1)
    have hnotK5C : ¬ (Fintype.card C = 5 ∧ C.toSimpleGraph = ⊤) := by
      rintro ⟨hcard, htop⟩
      let s : Finset V := Finset.univ.image (fun u : C => u.1)
      have hscard : s.card = 5 := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, hcard]
      have hsclique : G.IsClique (s : Set V) := by
        intro x hx y hy hxy
        simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
        obtain ⟨u, rfl⟩ := hx
        obtain ⟨w, rfl⟩ := hy
        have huw : u ≠ w := fun h => hxy (congrArg Subtype.val h)
        have hadj : C.toSimpleGraph.Adj u w := by rw [htop]; exact huw
        exact hadj
      exact hK5 s ⟨hsclique, hscard⟩
    exact exists_forestColoring_of_connected_degree_le_four C.toSimpleGraph hconnC hdegC hnotK5C
  choose cComp hcComp using hcomp
  let c : V → Bool := fun v => cComp (G.connectedComponentMk v) ⟨v, rfl⟩
  have hagree_aux : ∀ (C₁ C₂ : G.ConnectedComponent) (_ : C₁ = C₂)
      (u : V) (hu₁ : u ∈ C₁.supp) (hu₂ : u ∈ C₂.supp),
      cComp C₁ ⟨u, hu₁⟩ = cComp C₂ ⟨u, hu₂⟩ := by
    rintro C₁ _ rfl u hu₁ hu₂
    rfl
  have hacyc_col : ∀ col : Bool, (G.induce {v : V | c v = col}).IsAcyclic := by
    intro col w p hp
    let C := G.connectedComponentMk w.1
    have hsubC : ∀ z ∈ p.support, z.1 ∈ C.supp := by
      intro z hz
      have hr : (G.induce {v : V | c v = col}).Reachable w z := ⟨p.takeUntil z hz⟩
      have hrG : G.Reachable w.1 z.1 := hr.map (Embedding.induce {v : V | c v = col}).toHom
      exact ConnectedComponent.sound hrG.symm
    have hagree : ∀ u (hu : u ∈ C.supp), c u = cComp C ⟨u, hu⟩ := fun u hu =>
      hagree_aux (G.connectedComponentMk u) C hu u rfl hu
    have hacycC : (G.induce {v : V | v ∈ C.supp ∧ c v = col}).IsAcyclic := by
      cases col
      · exact isAcyclic_induce_of_subinduce hagree (hcComp C).1
      · exact isAcyclic_induce_of_subinduce hagree (hcComp C).2
    exact hacycC (walkInduce {v : V | v ∈ C.supp ∧ c v = col} p (fun z hz => ⟨hsubC z hz, z.2⟩))
      (isCycle_walkInduce {v : V | v ∈ C.supp ∧ c v = col} hp _)
  exact ⟨c, hacyc_col false, hacyc_col true⟩
theorem exists_forest_bipartition_of_degree_le_four
    (hdeg : ∀ u : V, G.degree u ≤ 4) (hK5 : G.CliqueFree 5) :
    ∃ A B : Set V, A ∪ B = Set.univ ∧ Disjoint A B ∧
      (G.induce A).IsAcyclic ∧ (G.induce B).IsAcyclic := by
  obtain ⟨c, hfalse, htrue⟩ :=
    exists_forestColoring_of_degree_le_four_of_cliqueFree_five G hdeg hK5
  refine ⟨{v | c v = false}, {v | c v = true}, ?_, ?_, hfalse, htrue⟩
  · ext v; cases c v <;> simp
  · rw [Set.disjoint_left]; intro v h0 h1; exact Bool.false_ne_true (h0.symm.trans h1)
theorem exists_finset_forest_bipartition_of_degree_le_four [DecidableEq V]
    (hdeg : ∀ u : V, G.degree u ≤ 4) (hK5 : G.CliqueFree 5) :
    ∃ A B : Finset V, A ∪ B = Finset.univ ∧ Disjoint A B ∧
      (G.induce (A : Set V)).IsAcyclic ∧ (G.induce (B : Set V)).IsAcyclic := by
  obtain ⟨c, hfalse, htrue⟩ :=
    exists_forestColoring_of_degree_le_four_of_cliqueFree_five G hdeg hK5
  refine ⟨Finset.univ.filter (fun v => c v = false), Finset.univ.filter (fun v => c v = true),
    ?_, ?_, ?_, ?_⟩
  · ext v; cases c v <;> simp
  · rw [Finset.disjoint_left]; intro v h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact Bool.false_ne_true (h0.symm.trans h1)
  · have hA : ((Finset.univ.filter (fun v => c v = false) : Finset V) : Set V) =
        {v | c v = false} := by ext v; simp
    rw [hA]
    exact hfalse
  · have hB : ((Finset.univ.filter (fun v => c v = true) : Finset V) : Set V) =
        {v | c v = true} := by ext v; simp
    rw [hB]
    exact htrue
omit [DecidableRel G.Adj] in
lemma nonempty_iso_K5_iff_card_five_and_top :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 5))) ↔ Fintype.card V = 5 ∧ G = ⊤ := by
  constructor
  · rintro ⟨e⟩
    refine ⟨?_, ?_⟩
    · simpa using Fintype.card_congr e.toEquiv
    · rw [G.eq_top_iff_forall_ne_adj]
      intro u v huv
      rw [← e.map_rel_iff]
      exact e.injective.ne huv
  · rintro ⟨hcard, htop⟩
    let e := Fintype.equivFinOfCardEq hcard
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro u v
    rw [htop, top_adj, top_adj]
    exact e.injective.ne_iff
theorem exists_forest_bipartition_of_connected_four_regular
    (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 4)
    (hnotK5 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 5)))) :
    ∃ A B : Set V, A ∪ B = Set.univ ∧ Disjoint A B ∧
      (G.induce A).IsAcyclic ∧ (G.induce B).IsAcyclic := by
  have hnot : ¬ (Fintype.card V = 5 ∧ G = ⊤) :=
    (nonempty_iso_K5_iff_card_five_and_top G).not.mp hnotK5
  obtain ⟨c, hfalse, htrue⟩ :=
    exists_forestColoring_of_connected_degree_le_four G hconn (fun u => (hreg u).le) hnot
  refine ⟨{v | c v = false}, {v | c v = true}, ?_, ?_, hfalse, htrue⟩
  · ext v; cases c v <;> simp
  · rw [Set.disjoint_left]; intro v h0 h1; exact Bool.false_ne_true (h0.symm.trans h1)
theorem exists_forest_bipartition_of_connected_four_regular_ne_top
    (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 4)
    (hne : G ≠ ⊤) :
    ∃ A B : Set V, A ∪ B = Set.univ ∧ Disjoint A B ∧
      (G.induce A).IsAcyclic ∧ (G.induce B).IsAcyclic := by
  refine exists_forest_bipartition_of_connected_four_regular G hconn hreg ?_
  rw [nonempty_iso_K5_iff_card_five_and_top G]
  exact fun h => hne h.2
theorem exists_forest_bipartition_of_connected_four_regular_card_ne_five
    (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 4)
    (hcard : Fintype.card V ≠ 5) :
    ∃ A B : Set V, A ∪ B = Set.univ ∧ Disjoint A B ∧
      (G.induce A).IsAcyclic ∧ (G.induce B).IsAcyclic := by
  refine exists_forest_bipartition_of_connected_four_regular G hconn hreg ?_
  rw [nonempty_iso_K5_iff_card_five_and_top G]
  exact fun h => hcard h.1
theorem exists_forest_bipartition_of_maxDegree_le_four
    (hmax : G.maxDegree ≤ 4) (hK5 : G.CliqueFree 5) :
    ∃ A B : Set V, A ∪ B = Set.univ ∧ Disjoint A B ∧
      (G.induce A).IsAcyclic ∧ (G.induce B).IsAcyclic :=
  exists_forest_bipartition_of_degree_le_four G
    (fun u => (G.degree_le_maxDegree u).trans hmax) hK5
theorem exists_finset_forest_bipartition_of_connected_four_regular [DecidableEq V]
    (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 4)
    (hnotK5 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 5)))) :
    ∃ A B : Finset V, A ∪ B = Finset.univ ∧ Disjoint A B ∧
      (G.induce (A : Set V)).IsAcyclic ∧ (G.induce (B : Set V)).IsAcyclic := by
  have hnot : ¬ (Fintype.card V = 5 ∧ G = ⊤) :=
    (nonempty_iso_K5_iff_card_five_and_top G).not.mp hnotK5
  obtain ⟨c, hfalse, htrue⟩ :=
    exists_forestColoring_of_connected_degree_le_four G hconn (fun u => (hreg u).le) hnot
  refine ⟨Finset.univ.filter (fun v => c v = false), Finset.univ.filter (fun v => c v = true),
    ?_, ?_, ?_, ?_⟩
  · ext v; cases c v <;> simp
  · rw [Finset.disjoint_left]; intro v h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact Bool.false_ne_true (h0.symm.trans h1)
  · have hA : ((Finset.univ.filter (fun v => c v = false) : Finset V) : Set V) =
        {v | c v = false} := by ext v; simp
    rw [hA]
    exact hfalse
  · have hB : ((Finset.univ.filter (fun v => c v = true) : Finset V) : Set V) =
        {v | c v = true} := by ext v; simp
    rw [hB]
    exact htrue
theorem not_exists_forest_bipartition_K5 :
    ¬ ∃ A B : Set (Fin 5), A ∪ B = Set.univ ∧ Disjoint A B ∧
      ((⊤ : SimpleGraph (Fin 5)).induce A).IsAcyclic ∧
      ((⊤ : SimpleGraph (Fin 5)).induce B).IsAcyclic := by
  classical
  rintro ⟨A, B, hunion, hdisj, hA, hB⟩
  have htri : ∀ {S : Set (Fin 5)}, 3 ≤ S.toFinset.card →
      ¬ ((⊤ : SimpleGraph (Fin 5)).induce S).IsAcyclic := by
    intro S hcard hacyc
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < S.toFinset.card)
    have hxS : x ∈ S := Set.mem_toFinset.mp hx
    have hyS : y ∈ S := Set.mem_toFinset.mp hy
    have hzS : z ∈ S := Set.mem_toFinset.mp hz
    let K := (⊤ : SimpleGraph (Fin 5)).induce S
    let x' : S := ⟨x, hxS⟩
    let y' : S := ⟨y, hyS⟩
    let z' : S := ⟨z, hzS⟩
    have h1 : K.Adj x' y' := hxy
    have h2 : K.Adj y' z' := hyz
    have h3 : K.Adj z' x' := hxz.symm
    let cyc : K.Walk x' x' := .cons h1 (.cons h2 (.cons h3 .nil))
    refine hacyc cyc ?_
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [cyc]⟩
    rw [Walk.isPath_def]
    simp [cyc, x', y', z', hyz, Ne.symm hxy, Ne.symm hxz]
  have hsum : A.toFinset.card + B.toFinset.card = 5 := by
    rw [← Finset.card_union_of_disjoint]
    · have hun : A.toFinset ∪ B.toFinset = Finset.univ := by
        ext x
        have hx : x ∈ A ∪ B := by rw [hunion]; trivial
        simpa using hx
      rw [hun, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      exact Set.disjoint_left.mp hdisj (Set.mem_toFinset.mp hxA) (Set.mem_toFinset.mp hxB)
  by_cases h3 : 3 ≤ A.toFinset.card
  · exact htri h3 hA
  · exact htri (by omega) hB
end MainTheorems
end ForestPartition
end
section -- FiveRegularCut
namespace Kostochka.FiveRegular
open SimpleGraph Finset
variable {V : Type*} [Fintype V]
def crossGraph (G : SimpleGraph V) (p : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ p x ≠ p y
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl
private noncomputable def cutPair (G : SimpleGraph V) (p : V → Bool) (x y : V) : ℤ := by
  classical
  exact if (crossGraph G p).Adj x y then 1 else 0
noncomputable def cutScore (G : SimpleGraph V) (p : V → Bool) : ℤ :=
  ∑ x, ∑ y, cutPair G p x y
omit [Fintype V] in
theorem crossing_reachable_of_maximal (G : SimpleGraph V) (p : V → Bool)
    (maximal : ∀ q, crossGraph G p ≤ crossGraph G q → crossGraph G q ≤ crossGraph G p) {u v : V} (huv : G.Adj u v) :
    (crossGraph G p).Reachable u v := by
  classical
  by_contra hdis
  let q := fun x => if (crossGraph G p).Reachable u x then !(p x) else p x
  have keep {x y : V} (h : (crossGraph G p).Adj x y) : (crossGraph G q).Adj x y := by
    have hab : (crossGraph G p).Reachable u x ↔ (crossGraph G p).Reachable u y :=
      ⟨fun hx => hx.trans h.reachable, fun hy => hy.trans h.symm.reachable⟩
    refine ⟨h.1, ?_⟩
    have hxy := h.2
    by_cases hx : (crossGraph G p).Reachable u x
    · simpa [q, hx, hab.mp hx] using hxy
    · have hy := mt hab.mpr hx
      simpa [q, hx, hy] using hxy
  have hsame : p u = p v := by
    by_contra hne
    exact hdis (show (crossGraph G p).Adj u v from ⟨huv, hne⟩).reachable
  have gained : (crossGraph G q).Adj u v := by
    refine ⟨huv, ?_⟩
    simp [q, hdis, hsame]
  exact hdis ((maximal q (fun _ _ h => keep h)) gained).reachable
theorem crossing_reachable_of_maximum (G : SimpleGraph V) (p : V → Bool)
    (maximum : ∀ q, cutScore G q ≤ cutScore G p) {u v : V} (huv : G.Adj u v) :
    (crossGraph G p).Reachable u v := by
  classical
  apply crossing_reachable_of_maximal G p _ huv
  intro q keep u v gained
  by_contra hno
  have mono (x y : V) : cutPair G p x y ≤ cutPair G q x y := by
    simp only [cutPair]
    split_ifs <;> first | decide | solve_by_elim [keep]
  have strict : cutPair G p u v < cutPair G q u v := by
    simp [cutPair, hno, gained]
  have whole : cutScore G p < cutScore G q := by
    unfold cutScore
    apply Finset.sum_lt_sum (fun x _ => Finset.sum_le_sum (fun y _ => mono x y))
    exact ⟨u, mem_univ _, Finset.sum_lt_sum (fun y _ => mono u y) ⟨v, mem_univ _, strict⟩⟩
  exact (maximum q).not_gt whole
private noncomputable def gainPair (G : SimpleGraph V) (p : V → Bool) (u v : V) : ℤ := by
  classical
  exact if G.Adj u v then (if p u = p v then 1 else -1) else 0
noncomputable def gain (G : SimpleGraph V) (p : V → Bool) (u : V) : ℤ :=
  ∑ v, gainPair G p u v
private noncomputable def flip (p : V → Bool) (u : V) : V → Bool := by
  classical
  exact fun v => if v = u then !(p v) else p v
omit [Fintype V] in
private theorem delta_pair [DecidableEq V] (G : SimpleGraph V) (p : V → Bool) (u x y : V) :
    cutPair G (flip p u) x y - cutPair G p x y =
      (if x = u then gainPair G p u y else 0) + (if y = u then gainPair G p u x else 0) := by
  classical
  by_cases hx : x = u <;> by_cases hy : y = u
  · subst x; subst y; simp [cutPair, crossGraph, gainPair]
  · subst x
    cases hp : p u <;> cases hp' : p y <;> by_cases ha : G.Adj u y <;>
      simp [cutPair, crossGraph, gainPair, flip, hy, hp, hp', ha]
  · subst y
    cases hp : p u <;> cases hp' : p x <;> by_cases ha : G.Adj u x <;>
      simp [cutPair, crossGraph, gainPair, flip, hx, hp, hp', ha, G.adj_comm x u]
  · by_cases hadj : G.Adj x y <;> by_cases hxy : p x = p y <;>
      simp [cutPair, crossGraph, flip, hx, hy, hadj, hxy]
private theorem cutScore_flip (G : SimpleGraph V) (p : V → Bool) (u : V) :
    cutScore G (flip p u) - cutScore G p = 2 * gain G p u := by
  classical
  unfold gain cutScore
  simp only [← Finset.sum_sub_distrib, delta_pair, Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel, two_mul]
theorem gain_nonpos_of_maximum (G : SimpleGraph V) (p : V → Bool)
    (maximum : ∀ q, cutScore G q ≤ cutScore G p) (u : V) : gain G p u ≤ 0 := by
  have := maximum (flip p u)
  have := cutScore_flip G p u
  omega
private theorem gain_other_flip (G : SimpleGraph V) (p : V → Bool) {u v : V}
    (hadj : G.Adj u v) (hop : p u ≠ p v) :
    gain G (flip p u) v = gain G p v + 2 := by
  classical
  have hvu := hadj.ne.symm
  have aux (x : V) : gainPair G (flip p u) v x = gainPair G p v x + (if x = u then 2 else 0) := by
    by_cases hxu : x = u
    · subst x
      cases hu : p u <;> cases hv : p v <;> simp_all [gainPair, flip, hadj.symm]
    · simp [gainPair, flip, hvu, hxu]
  simp [gain, aux, Finset.sum_add_distrib]
theorem separated_balanced_nonadjacent (G : SimpleGraph V) (p : V → Bool)
    (maximum : ∀ q, cutScore G q ≤ cutScore G p) {u v : V}
    (hop : p u ≠ p v) (hu : gain G p u = 0) (hv : gain G p v = 0) : ¬ G.Adj u v := by
  intro hadj
  have step := cutScore_flip G p u
  have equ : cutScore G (flip p u) = cutScore G p := by omega
  have second := gain_nonpos_of_maximum G (flip p u) (fun q => equ ▸ maximum q) v
  have inc := gain_other_flip G p hadj hop
  omega
noncomputable def insideDegree (G : SimpleGraph V) (p : V → Bool) (u : V) : ℕ := by
  classical
  exact (univ.filter (fun v => G.Adj u v ∧ p u = p v)).card
private theorem gain_eq (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Bool) (u : V) :
    gain G p u = 2 * (insideDegree G p u : ℤ) - G.degree u := by
  classical
  have terms (v : V) : gainPair G p u v = 2 * (if G.Adj u v ∧ p u = p v then (1 : ℤ) else 0) -
      (if G.Adj u v then 1 else 0) := by
    by_cases ha : G.Adj u v <;> by_cases hp : p u = p v <;> simp [gainPair, ha, hp]
  simp only [gain, terms, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp only [insideDegree, ← G.card_neighborFinset_eq_degree u, neighborFinset_eq_filter]
  congr 4
  ext v
  simp
private theorem gain_remove_matching (G : SimpleGraph V) (M : G.Subgraph)
    (hM : M.IsPerfectMatching) (p : V → Bool) (u : V) :
    gain G p u ≤ gain (G \ M.spanningCoe) p u + 1 := by
  classical
  obtain ⟨w, hw, huni⟩ := hM.1 (hM.2 u)
  have aux (v : V) : gainPair G p u v = gainPair (G \ M.spanningCoe) p u v +
      (if v = w then gainPair G p u w else 0) := by
    by_cases hv : v = w
    · subst v; simp [gainPair, hw, sdiff_adj, Subgraph.spanningCoe_adj]
    · have hnot : ¬ M.Adj u v := fun hh => hv (huni v hh)
      simp [gainPair, sdiff_adj, Subgraph.spanningCoe_adj, hnot, hv]
  have hsum := Finset.sum_congr (s₁ := univ) rfl (fun v _ => aux v)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true] at hsum
  change gain G p u = gain (G \ M.spanningCoe) p u + gainPair G p u w at hsum
  have hle : gainPair G p u w ≤ 1 := by
    unfold gainPair
    split_ifs <;> decide
  omega
private theorem exists_lex_cut (H G : SimpleGraph V) :
    ∃ p : V → Bool, (∀ q, cutScore H q ≤ cutScore H p) ∧
      ∀ q, cutScore H q = cutScore H p → cutScore G q ≤ cutScore G p := by
  classical
  obtain ⟨p, _, hp⟩ := univ.exists_max_image (cutScore H) univ_nonempty
  let tied := univ.filter (fun q => cutScore H q = cutScore H p)
  have ht : tied.Nonempty := ⟨p, by simp [tied]⟩
  obtain ⟨r, hr, hrmax⟩ := tied.exists_max_image (cutScore G) ht
  have he : cutScore H r = cutScore H p := (mem_filter.mp hr).2
  exact ⟨r, fun q => he ▸ hp q (mem_univ _), fun q hq => hrmax q (by simp [tied, hq, he])⟩
theorem exists_matching_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 5) (M : G.Subgraph) (hm : M.IsPerfectMatching) :
    let H := G \ M.spanningCoe
    ∃ p : V → Bool, (∀ u, insideDegree G p u ≤ 2) ∧
      (∀ u v, H.Adj u v → (crossGraph H p).Reachable u v) ∧
      (∀ u v, p u ≠ p v → insideDegree H p u = 2 → insideDegree H p v = 2 → ¬ H.Adj u v) := by
  classical
  let H := G \ M.spanningCoe
  obtain ⟨p, hmax, htie⟩ := exists_lex_cut H G
  refine ⟨p, ?_, fun u v huv => crossing_reachable_of_maximum H p hmax huv, ?_⟩
  · intro u
    by_contra! hlarge
    have gpos : 0 < gain G p u := by rw [gain_eq, regular u]; omega
    have hcomp := gain_remove_matching G M hm p u
    change gain G p u ≤ gain H p u + 1 at hcomp
    have hneg := gain_nonpos_of_maximum H p hmax u
    have hflip := cutScore_flip H p u
    have heq : cutScore H (flip p u) = cutScore H p := by omega
    have hle := htie (flip p u) heq
    have := cutScore_flip G p u
    omega
  · intro u v hop hdu hdv
    have hreg (x : V) : H.degree x = 4 := by
      obtain ⟨y, hy, huniq⟩ := hm.1 (hm.2 x)
      have diff : H.neighborFinset x = (G.neighborFinset x).erase y := by
        ext z
        simpa only [H, mem_neighborFinset, sdiff_adj, Subgraph.spanningCoe_adj, mem_erase] using
          (show G.Adj x z ∧ ¬ M.Adj x z ↔ z ≠ y ∧ G.Adj x z from by
            have hmem : M.Adj x z ↔ z = y := ⟨fun h => huniq z h, fun e => e ▸ hy⟩
            tauto)
      rw [← H.card_neighborFinset_eq_degree, diff, Finset.card_erase_of_mem, G.card_neighborFinset_eq_degree,
        regular x]
      exact (G.mem_neighborFinset _ _).mpr (M.adj_sub hy)
    apply separated_balanced_nonadjacent H p hmax hop
    · rw [gain_eq, hreg, hdu]; decide
    · rw [gain_eq, hreg, hdv]; decide
end Kostochka.FiveRegular
end
section -- DegreeFourCut
namespace Kostochka.Cut
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def ForestCut (c : V → Bool) : Prop :=
  ∃ rank : V → ℕ, ∀ u, ((G.neighborFinset u).filter
    (fun w => c w = c u ∧ rank w ≤ rank u)).card ≤ 1
private def weight (c : V → Bool) (u v : V) : ℕ :=
  if G.Adj u v ∧ c u = c v then 1 else 0
private def energy (c : V → Bool) : ℕ := ∑ u, ∑ v, weight G c u v
omit [Fintype V] [DecidableEq V] in
private theorem weight_symm (c : V → Bool) (u v : V) :
    weight G c u v = weight G c v u := by simp [weight, G.adj_comm, eq_comm]
omit [DecidableEq V] in
private theorem weight_count (c : V → Bool) (u : V) :
    (∑ v, weight G c u v) = ((G.neighborFinset u).filter fun v => c v = c u).card := by
  classical
  simp only [weight, Finset.sum_boole]
  apply congrArg Finset.card
  ext v
  simp [eq_comm]
private theorem split_energy (c : V → Bool) (x : V) :
    energy G c = (∑ u ∈ univ.erase x, ∑ v ∈ univ.erase x, weight G c u v)
      + 2 * ((G.neighborFinset x).filter fun v => c v = c x).card := by
  classical
  have split (f : V → ℕ) : (∑ u, f u) = (∑ u ∈ univ.erase x, f u) + f x :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ x)).symm
  have diag : weight G c x x = 0 := by simp [weight]
  have row : (∑ v ∈ univ.erase x, weight G c x v) =
      ((G.neighborFinset x).filter fun v => c v = c x).card := by
    rw [← weight_count G, split (weight G c x), diag, Nat.add_zero]
  have col : (∑ v ∈ univ.erase x, weight G c v x) =
      ((G.neighborFinset x).filter fun v => c v = c x).card := by
    convert row using 1
    exact Finset.sum_congr rfl fun v _ => weight_symm G c v x
  unfold energy
  rw [split (fun u => ∑ v, weight G c u v)]
  simp_rw [split (weight G c _)]
  rw [Finset.sum_add_distrib, col, row, diag]
  omega
def flip (c : V → Bool) (v u : V) : Bool := if u = v then !c u else c u
private theorem flip_count (c : V → Bool) (v : V) :
    ((G.neighborFinset v).filter (fun w => flip c v w = flip c v v)).card +
      ((G.neighborFinset v).filter (fun w => c w = c v)).card = G.degree v := by
  classical
  have heq : (G.neighborFinset v).filter (fun w => flip c v w = flip c v v) =
      (G.neighborFinset v).filter (fun w => ¬ c w = c v) := by
    ext w
    by_cases h : w = v
    · subst w; simp
    · cases hv : c v <;> cases hw : c w <;> simp [flip, h, hv, hw]
  rw [heq, Nat.add_comm, Finset.card_filter_add_card_filter_not, G.card_neighborFinset_eq_degree]
private theorem flip_forest {c : V → Bool} (hc : ForestCut G c) (v : V)
    (hv : ((G.neighborFinset v).filter (fun w => flip c v w = flip c v v)).card ≤ 1) :
    ForestCut G (flip c v) := by
  classical
  obtain ⟨rank, hr⟩ := hc
  let fresh := univ.sup rank + 1
  let r (w : V) := if w = v then fresh else rank w
  refine ⟨r, fun u => ?_⟩
  by_cases hu : u = v
  · subst u
    apply Nat.le_trans _ hv
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hw, h, _⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hw, h⟩
  · apply Nat.le_trans _ (hr u)
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hwu, hcol, hle⟩ := Finset.mem_filter.mp hw
    have hwv : w ≠ v := by
      rintro rfl
      have hb : rank u ≤ univ.sup rank := Finset.le_sup (f := rank) (mem_univ u)
      simp [r, fresh, hu] at hle
      omega
    exact Finset.mem_filter.mpr ⟨hwu, by simpa [flip, hwv, hu] using hcol,
      by simpa [r, hwv, hu] using hle⟩
private theorem optimized_cut (h : ∃ c, ForestCut G c) :
    ∃ c, ForestCut G c ∧ ∀ d, ForestCut G d → energy G c ≤ energy G d := by
  classical
  let choices := univ.filter (fun c : V → Bool => ForestCut G c)
  obtain ⟨c, hc, hmin⟩ := choices.exists_min_image (energy G)
    (by obtain ⟨c, hc⟩ := h; exact ⟨c, by simpa [choices] using hc⟩)
  exact ⟨c, by simpa [choices] using hc, fun d hd => hmin d (by simpa [choices] using hd)⟩
private theorem bounded_of_min {c : V → Bool} (forest : ForestCut G c)
    (hmin : ∀ d, ForestCut G d → energy G c ≤ energy G d) (hdeg : ∀ u, G.degree u ≤ 4)
    (u : V) : ((G.neighborFinset u).filter fun w => c w = c u).card ≤ 2 := by
  classical
  by_contra! bad
  have count := flip_count G c u
  have small : ((G.neighborFinset u).filter (fun w => flip c u w = flip c u u)).card ≤ 1 := by
    have := hdeg u; omega
  have newForest := flip_forest G forest u small
  have best := hmin (flip c u) newForest
  have off : (∑ x ∈ univ.erase u, ∑ y ∈ univ.erase u, weight G (flip c u) x y) =
      (∑ x ∈ univ.erase u, ∑ y ∈ univ.erase u, weight G c x y) := by
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    simp [weight, flip, (Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp hy).1]
  rw [split_energy G c u, split_energy G (flip c u) u, off] at best
  omega
omit [DecidableEq V] in
private theorem maximal_of_min {c : V → Bool} (hc : ForestCut G c)
    (hmin : ∀ d, ForestCut G d → energy G c ≤ energy G d) (d : V → Bool)
    (hinc : ∀ x y, G.Adj x y → c x ≠ c y → d x ≠ d y) :
    ∀ x y, G.Adj x y → d x ≠ d y → c x ≠ c y := by
  classical
  have same {x y : V} (hxy : G.Adj x y) (hd : d x = d y) : c x = c y := by
    by_contra h
    exact hinc _ _ hxy h hd
  obtain ⟨rank, hr⟩ := hc
  have hforest : ForestCut G d := by
    refine ⟨rank, fun u => Nat.le_trans (Finset.card_le_card ?_) (hr u)⟩
    intro w hw
    obtain ⟨hwu, hcol, hle⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hwu, same ((G.mem_neighborFinset _ _).mp hwu).symm hcol, hle⟩
  have mono (x y : V) : weight G d x y ≤ weight G c x y := by
    unfold weight
    split_ifs with hd hc hc <;> first | omega | exact False.elim (hc ⟨hd.1, same hd.1 hd.2⟩)
  intro x y hxy hd hcol
  have lt : weight G d x y < weight G c x y := by simp [weight, hxy, hd, hcol]
  have strict : energy G d < energy G c := Finset.sum_lt_sum
    (fun v _ => Finset.sum_le_sum (fun w _ => mono v w))
    ⟨x, mem_univ x, Finset.sum_lt_sum (fun w _ => mono x w) ⟨y, mem_univ y, lt⟩⟩
  exact (Nat.not_lt_of_ge (hmin d hforest)) strict
theorem bounded_forest_cut (h : ∃ c, ForestCut G c) (hdeg : ∀ u, G.degree u ≤ 4) :
    ∃ c, ForestCut G c ∧
      (∀ u, ((G.neighborFinset u).filter fun w => c w = c u).card ≤ 2) ∧
      ∀ d : V → Bool, (∀ x y, G.Adj x y → c x ≠ c y → d x ≠ d y) →
        ∀ x y, G.Adj x y → d x ≠ d y → c x ≠ c y := by
  obtain ⟨c, hc, hmin⟩ := optimized_cut G h
  exact ⟨c, hc, bounded_of_min G hc hmin hdeg, maximal_of_min G hc hmin⟩
theorem forest_cut_with_connected_cross_edges (h : ∃ c, ForestCut G c) (hdeg : ∀ u, G.degree u ≤ 4) :
    ∃ c, ForestCut G c ∧
      (∀ u, ((G.neighborFinset u).filter fun w => c w = c u).card ≤ 2) ∧
      ∀ x y, G.Adj x y → (FiveRegular.crossGraph G c).Reachable x y := by
  obtain ⟨c, hc, hb, hm⟩ := bounded_forest_cut G h hdeg
  refine ⟨c, hc, hb, fun x y hxy => FiveRegular.crossing_reachable_of_maximal G c ?_ hxy⟩
  intro d h a b hd
  exact ⟨hd.1, hm d (fun u v huv hne => (h (show (FiveRegular.crossGraph G c).Adj u v from ⟨huv, hne⟩)).2) a b hd.1 hd.2⟩
end Kostochka.Cut
end
section -- ForestOrder
namespace Kostochka.Cut
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def LeafOrder (rank : V → ℕ) : Prop :=
  ∀ v x y, G.Adj v x → G.Adj v y → rank x ≤ rank v → rank y ≤ rank v → x = y
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem exists_leaf [Nonempty V] (forest : G.IsAcyclic) :
    ∃ v, ∀ x y, G.Adj v x → G.Adj v y → x = y := by
  classical
  let C := G.connectedComponentMk (Classical.arbitrary V)
  let : Fintype C := Fintype.ofFinite C
  have tree : C.toSimpleGraph.IsTree := ⟨C.connected_toSimpleGraph, forest.induce C.supp⟩
  have leaf : ∃ v : C, ∀ x y : C, C.toSimpleGraph.Adj v x → C.toSimpleGraph.Adj v y → x = y := by
    rcases subsingleton_or_nontrivial C with hs | hn
    · exact ⟨⟨C.out, C.out_eq⟩, fun x y _ _ => hs.elim x y⟩
    · obtain ⟨v, hv⟩ := tree.exists_vert_degree_one_of_nontrivial
      obtain ⟨_, _, unique⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      exact ⟨v, fun x y hx hy => (unique x hx).trans (unique y hy).symm⟩
  obtain ⟨v, hv⟩ := leaf
  refine ⟨v.val, fun x y hx hy => ?_⟩
  let x' : C := ⟨x,C.mem_supp_of_adj_mem_supp v.property hx⟩
  let y' : C := ⟨y,C.mem_supp_of_adj_mem_supp v.property hy⟩
  exact congrArg Subtype.val (hv x' y' hx hy)
omit [DecidableRel G.Adj] in
theorem leafOrder_of_isAcyclic (forest : G.IsAcyclic) : ∃ rank, LeafOrder G rank := by
  classical
  have go (s : Finset V) : ∃ r : V → ℕ, ∀ v ∈ s, ∀ x ∈ s, ∀ y ∈ s,
      G.Adj v x → G.Adj v y → r x ≤ r v → r y ≤ r v → x = y := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hs : s.Nonempty
      · let : Nonempty (s : Set V) := ⟨⟨hs.choose, hs.choose_spec⟩⟩
        obtain ⟨v, hv⟩ := exists_leaf (G.induce (s : Set V)) (forest.induce _)
        obtain ⟨r, hr⟩ := ih (s.erase v.val) (Finset.erase_ssubset v.property)
        let fresh := univ.sup r + 1
        let rr (z : V) := if z = v.val then fresh else r z
        have high (z : V) : r z < fresh := Nat.lt_succ_of_le (Finset.le_sup (f := r) (mem_univ z))
        refine ⟨rr, ?_⟩
        intro w hw x hx y hy wx wy rx ry
        by_cases hwv : w = v.val
        · subst w
          exact congrArg Subtype.val (hv ⟨x,hx⟩ ⟨y,hy⟩ wx wy)
        · have nx : x ≠ v.val := by
            intro hxv
            have : fresh ≤ r w := by simpa [rr, hxv, hwv] using rx
            exact (high w).not_ge this
          have ny : y ≠ v.val := by
            intro hyv
            have : fresh ≤ r w := by simpa [rr, hyv, hwv] using ry
            exact (high w).not_ge this
          exact hr w (mem_erase.mpr ⟨hwv,hw⟩) x (mem_erase.mpr ⟨nx,hx⟩) y (mem_erase.mpr ⟨ny,hy⟩)
            wx wy (by simpa [rr,nx,hwv] using rx) (by simpa [rr,ny,hwv] using ry)
      · exact ⟨fun _ => 0, fun v hv => (hs ⟨v,hv⟩).elim⟩
  obtain ⟨r, hr⟩ := go univ
  exact ⟨r, fun v x y => hr v (mem_univ _) x (mem_univ _) y (mem_univ _)⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem isAcyclic_of_leafOrder {r : V → ℕ} (ord : LeafOrder G r) : G.IsAcyclic := by
  classical
  rw [isAcyclic_iff_free_cycleGraph]
  intro n hn hc
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 3 m] at hc
  obtain ⟨f⟩ := hc
  obtain ⟨v, _, maxv⟩ := Finset.exists_max_image univ (fun i => r (f i)) Finset.univ_nonempty
  let N := (cycleGraph (m + 3)).neighborFinset v
  have two : N.card = 2 := cycleGraph_degree_three_le
  have small : N.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    apply f.injective
    exact ord (f v) (f x) (f y) (f.toHom.map_rel' ((mem_neighborFinset _ _ _).mp hx))
      (f.toHom.map_rel' ((mem_neighborFinset _ _ _).mp hy)) (maxv x (mem_univ x)) (maxv y (mem_univ y))
  omega
theorem forestCut_iff_induce (c : V → Bool) :
    ForestCut G c ↔ ∀ b, (G.induce {v | c v = b}).IsAcyclic := by
  classical
  constructor
  · rintro ⟨r, hr⟩ b
    apply isAcyclic_of_leafOrder _ (r := fun v => r v.val)
    intro v x y vx vy rx ry
    have h := Finset.card_le_one.mp (hr v.val)
    exact Subtype.ext (h x.val (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr vx,
        x.property.trans v.property.symm, rx⟩) y.val
      (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr vy, y.property.trans v.property.symm, ry⟩))
  · intro h
    choose r hr using fun b => leafOrder_of_isAcyclic _ (h b)
    let rank (v : V) := r (c v) ⟨v,rfl⟩
    refine ⟨rank, fun v => Finset.card_le_one.mpr ?_⟩
    intro x hx y hy
    obtain ⟨hvx, ex, rx⟩ := mem_filter.mp hx
    obtain ⟨hvy, ey, ry⟩ := mem_filter.mp hy
    have atSide (w : V) {b : Bool} (e : c w = b) : rank w = r b ⟨w,e⟩ := by
      subst b; rfl
    exact congrArg Subtype.val (hr (c v) ⟨v,rfl⟩ ⟨x,ex⟩ ⟨y,ey⟩
      ((G.mem_neighborFinset _ _).mp hvx) ((G.mem_neighborFinset _ _).mp hvy)
      (by simpa only [atSide x ex] using rx) (by simpa only [atSide y ey] using ry))
end Kostochka.Cut
end
section -- Factors
namespace Kostochka
open SimpleGraph Finset
section Eulerian
variable {W : Type*}
private lemma countP_edges_eq_card_filter [DecidableEq W] {H : SimpleGraph W} {u v : W}
    {p : H.Walk u v} (hp : p.IsTrail) (x : W) :
    p.edges.countP (fun e => x ∈ e) = (hp.edgesFinset.filter (fun e => x ∈ e)).card := by
  rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
  rfl
private lemma degree_deleteEdges_walk_add_countP [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {u v : W} {p : H.Walk u v}
    [DecidableRel (H.deleteEdges p.edgeSet).Adj] (hp : p.IsTrail) (x : W) :
    (H.deleteEdges p.edgeSet).degree x + p.edges.countP (fun e => x ∈ e) = H.degree x := by
  rw [countP_edges_eq_card_filter hp x, ← card_incidenceFinset_eq_degree,
    ← card_incidenceFinset_eq_degree]
  have h1 : (H.deleteEdges p.edgeSet).incidenceFinset x =
      (H.incidenceFinset x).filter (fun e => e ∉ hp.edgesFinset) := by
    ext e
    simp only [mem_incidenceFinset, mem_filter, incidenceSet, Set.mem_ofPred_eq,
      edgeSet_deleteEdges, Set.mem_sdiff, Walk.mem_edgeSet]
    tauto
  have h2 : hp.edgesFinset.filter (fun e => x ∈ e) =
      (H.incidenceFinset x).filter (fun e => e ∈ hp.edgesFinset) := by
    ext e
    simp only [mem_filter, mem_incidenceFinset, incidenceSet, Set.mem_ofPred_eq]
    exact ⟨fun ⟨he, hx⟩ => ⟨⟨p.edges_subset_edgeSet he, hx⟩, he⟩,
      fun ⟨⟨_, hx⟩, he⟩ => ⟨he, hx⟩⟩
  rw [h1, h2, add_comm]
  exact Finset.card_filter_add_card_filter_not (fun e => e ∈ hp.edgesFinset)
private lemma exists_nonempty_closed_isTrail_of_even_degree [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (heven : ∀ x : W, Even (H.degree x)) {w : W} (hw : 0 < H.degree w) :
    ∃ c : H.Walk w w, c.IsTrail ∧ 0 < c.length := by
  classical
  let S : Set ℕ := {n | ∃ (z : W) (t : H.Walk w z), t.IsTrail ∧ t.length = n}
  have hS_fin : S.Finite :=
    (Set.finite_le_nat H.edgeFinset.card).subset fun n ⟨_, _, ht, hn⟩ =>
      hn ▸ ht.length_le_card_edgeFinset
  have hS_ne : S.Nonempty := ⟨0, w, Walk.nil, Walk.IsTrail.nil, rfl⟩
  obtain ⟨m, ⟨z, t, ht, rfl⟩, hmax⟩ := hS_fin.exists_maximal hS_ne
  have ht_pos : 0 < t.length := by
    obtain ⟨w', hww'⟩ := (H.degree_pos_iff_exists_adj w).mp hw
    have h1 : 1 ∈ S := ⟨w', Walk.cons hww' Walk.nil, by simp, rfl⟩
    have hle : 1 ≤ t.length := by
      by_contra hlt
      have ht0 : t.length < 1 := Nat.lt_of_not_ge hlt
      exact absurd (hmax h1 ht0.le) (by omega)
    exact lt_of_lt_of_le Nat.zero_lt_one hle
  have hzw : z = w := by
    by_contra hne
    have hne' : w ≠ z := Ne.symm hne
    have hnotEven : ¬ Even (t.edges.countP (fun e => z ∈ e)) := by
      rw [ht.even_countP_edges_iff z]
      intro h
      exact (h hne').2 rfl
    have hdeg_eq := degree_deleteEdges_walk_add_countP ht z
    have hdel_pos : 0 < (H.deleteEdges t.edgeSet).degree z := by
      by_contra hzero
      have h0 : (H.deleteEdges t.edgeSet).degree z = 0 := Nat.eq_zero_of_not_pos hzero
      rw [h0, zero_add] at hdeg_eq
      exact hnotEven (hdeg_eq ▸ heven z)
    obtain ⟨z', hzz'⟩ := ((H.deleteEdges t.edgeSet).degree_pos_iff_exists_adj z).mp hdel_pos
    rw [deleteEdges_adj] at hzz'
    have hnotmem : s(z, z') ∉ t.edges := hzz'.2
    have hconcat_trail : (t.concat hzz'.1).IsTrail := by
      rw [Walk.concat_eq_append, Walk.isTrail_append]
      refine ⟨ht, by simp, ?_⟩
      intro e he1 he2
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he2
      exact hnotmem (he2 ▸ he1)
    have hmem : t.length + 1 ∈ S := ⟨z', t.concat hzz'.1, hconcat_trail, t.length_concat hzz'.1⟩
    exact absurd (hmax hmem (Nat.le_succ _)) (by omega)
  subst hzw
  exact ⟨t, ht, ht_pos⟩
theorem exists_closed_isEulerian [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hconn : H.Connected) (heven : ∀ x : W, Even (H.degree x)) :
    ∃ (r : W) (p : H.Walk r r), p.IsEulerian := by
  classical
  let S : Set ℕ := {n | ∃ (u : W) (p : H.Walk u u), p.IsTrail ∧ p.length = n}
  have hS_fin : S.Finite :=
    (Set.finite_le_nat H.edgeFinset.card).subset fun n ⟨_, _, hp, hn⟩ =>
      hn ▸ hp.length_le_card_edgeFinset
  obtain ⟨r₀⟩ := hconn.nonempty
  have hS_ne : S.Nonempty := ⟨0, r₀, Walk.nil, Walk.IsTrail.nil, rfl⟩
  obtain ⟨m, ⟨u, p, hp, rfl⟩, hmax⟩ := hS_fin.exists_maximal hS_ne
  refine ⟨u, p, hp.isEulerian_of_forall_mem fun e he => ?_⟩
  by_contra hnotmem
  let H' : SimpleGraph W := H.deleteEdges p.edgeSet
  have heven' : ∀ x : W, Even (H'.degree x) := by
    intro x
    have hsum := degree_deleteEdges_walk_add_countP hp x
    have hp_even : Even (p.edges.countP (fun e => x ∈ e)) :=
      (hp.even_countP_edges_iff x).mpr fun hne => (hne rfl).elim
    have hadd : Even (H'.degree x + p.edges.countP (fun e => x ∈ e)) := hsum ▸ heven x
    exact (Nat.even_add.mp hadd).mpr hp_even
  have hex_w : ∃ w ∈ p.support, 0 < H'.degree w := by
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := he
      have hab' : H'.Adj a b := by
        rw [deleteEdges_adj]
        exact ⟨hab, hnotmem⟩
      by_cases ha : a ∈ p.support
      · exact ⟨a, ha, hab'.degree_pos_left⟩
      · obtain ⟨q⟩ := hconn u a
        obtain ⟨d, _, hd_fst, hd_snd⟩ :=
          q.exists_boundary_dart {x | x ∈ p.support} p.start_mem_support ha
        have hd_notmem : s(d.fst, d.snd) ∉ p.edges := fun hmem =>
          hd_snd (p.snd_mem_support_of_mem_edges hmem)
        have hd_adj' : H'.Adj d.fst d.snd := by
          rw [deleteEdges_adj]
          exact ⟨d.adj, hd_notmem⟩
        exact ⟨d.fst, hd_fst, hd_adj'.degree_pos_left⟩
  obtain ⟨w, hw_supp, hw_pos⟩ := hex_w
  obtain ⟨c, hc_trail, hc_pos⟩ := exists_nonempty_closed_isTrail_of_even_degree heven' hw_pos
  let cH : H.Walk w w := c.mapLe (H.deleteEdges_le p.edgeSet)
  let p' : H.Walk w w := p.rotate w hw_supp
  have hcH_edges : cH.edges = c.edges := Walk.edges_mapLe_eq_edges _ _
  have hcH_trail : cH.IsTrail := by
    rw [Walk.isTrail_def, hcH_edges]
    exact hc_trail.edges_nodup
  have hp'_trail : p'.IsTrail := hp.rotate hw_supp
  have hdisj : p'.edges.Disjoint cH.edges := by
    intro e' he1 he2
    have he1' : e' ∈ p.edges := (p.rotate_edges w hw_supp).perm.mem_iff.mp he1
    rw [hcH_edges] at he2
    have he2' : e' ∈ H'.edgeSet := c.edges_subset_edgeSet he2
    rw [edgeSet_deleteEdges] at he2'
    exact he2'.2 he1'
  have hcomb_trail : (p'.append cH).IsTrail :=
    (Walk.isTrail_append p' cH).mpr ⟨hp'_trail, hcH_trail, hdisj⟩
  have hcomb_len : (p'.append cH).length = p.length + c.length := by
    rw [Walk.length_append, Walk.length_rotate, Walk.length_mapLe]
  have hmem : p.length + c.length ∈ S := ⟨w, p'.append cH, hcomb_trail, hcomb_len⟩
  have hle : p.length + c.length ≤ p.length := hmax hmem (Nat.le_add_right _ _)
  omega
lemma IsEulerian.length_eq_card_edgeFinset [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {u v : W} {p : H.Walk u v} (hp : p.IsEulerian) :
    p.length = H.edgeFinset.card := by
  have h1 : p.edges.toFinset = H.edgeFinset := by
    ext e
    simp [hp.mem_edges_iff]
  rw [← h1, List.toFinset_card_of_nodup hp.isTrail.edges_nodup, p.length_edges]
end Eulerian
section AlternatingPartition
variable {W : Type*}
mutual
def evenEdges {H : SimpleGraph W} : ∀ {u v : W}, H.Walk u v → List (Sym2 W)
  | _, _, .nil => []
  | a, _, .cons (v := b) _ q => s(a, b) :: oddEdges q
def oddEdges {H : SimpleGraph W} : ∀ {u v : W}, H.Walk u v → List (Sym2 W)
  | _, _, .nil => []
  | _, _, .cons _ q => evenEdges q
end
private lemma perm_evenEdges_append_oddEdges {H : SimpleGraph W} {u v : W} (w : H.Walk u v) :
    (evenEdges w ++ oddEdges w).Perm w.edges := by
  induction w with
  | nil => simp [evenEdges, oddEdges]
  | cons h q ih =>
    simp only [evenEdges, oddEdges, Walk.edges_cons, List.cons_append]
    exact (List.perm_append_comm.trans ih).cons _
private lemma countP_evenEdges_sub_oddEdges [DecidableEq W] {H : SimpleGraph W} {u v : W}
    (w : H.Walk u v) (x : W) :
    ((evenEdges w).countP (fun e => x ∈ e) : ℤ) - ((oddEdges w).countP (fun e => x ∈ e) : ℤ) =
      (if x = u then 1 else 0) + (-1 : ℤ) ^ w.length * (if x = v then -1 else 0) := by
  induction w with
  | nil =>
    simp only [evenEdges, oddEdges, List.countP_nil, Nat.cast_zero, sub_self, Walk.length_nil,
      pow_zero, one_mul]
    split_ifs <;> ring
  | @cons a b c h q ih =>
    have hab : a ≠ b := h.ne
    have hmem : ((decide (x ∈ s(a, b))).toNat : ℤ) =
        (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
      by_cases hxa : x = a <;> by_cases hxb : x = b
      · exact absurd (hxa.symm.trans hxb) hab
      · simp [Sym2.mem_iff, hxa, hab]
      · simp [Sym2.mem_iff, hxb, hab.symm]
      · simp [Sym2.mem_iff, hxa, hxb]
    simp only [evenEdges, oddEdges, List.countP_cons, Walk.length_cons, pow_succ']
    have hstep :
        (((oddEdges q).countP (fun e => x ∈ e) + (if decide (x ∈ s(a, b)) then 1 else 0) : ℕ) : ℤ) =
        ((oddEdges q).countP (fun e => x ∈ e) : ℤ) + ((decide (x ∈ s(a, b))).toNat : ℤ) := by
      cases decide (x ∈ s(a, b)) <;> simp
    rw [hstep, hmem]
    linarith
private lemma countP_evenEdges_eq_oddEdges [DecidableEq W] {H : SimpleGraph W} {r : W}
    (p : H.Walk r r) (hlen : Even p.length) (x : W) :
    (evenEdges p).countP (fun e => x ∈ e) = (oddEdges p).countP (fun e => x ∈ e) := by
  have h := countP_evenEdges_sub_oddEdges p x
  rw [hlen.neg_one_pow, one_mul] at h
  have hzero : ((evenEdges p).countP (fun e => x ∈ e) : ℤ) -
      ((oddEdges p).countP (fun e => x ∈ e) : ℤ) = 0 := by
    rw [h]
    split_ifs <;> ring
  omega
private def graphOfEdgeList {H : SimpleGraph W} (L : List (Sym2 W))
    (hL : ∀ e ∈ L, e ∈ H.edgeSet) : SimpleGraph W where
  Adj x y := s(x, y) ∈ L
  symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun x h => H.loopless.irrefl x (hL s(x, x) h)⟩
private instance decRelGraphOfEdgeList [DecidableEq W] {H : SimpleGraph W} (L : List (Sym2 W))
    (hL : ∀ e ∈ L, e ∈ H.edgeSet) : DecidableRel (graphOfEdgeList L hL).Adj :=
  fun x y => inferInstanceAs (Decidable (s(x, y) ∈ L))
private lemma degree_graphOfEdgeList [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (L : List (Sym2 W)) (hL : ∀ e ∈ L, e ∈ H.edgeSet) (hnodup : L.Nodup) (x : W) :
    (graphOfEdgeList L hL).degree x = L.countP (fun e => x ∈ e) := by
  rw [← card_incidenceFinset_eq_degree]
  have hinc : (graphOfEdgeList L hL).incidenceFinset x = (L.filter (fun e => x ∈ e)).toFinset := by
    ext e
    rw [mem_incidenceFinset, List.mem_toFinset, List.mem_filter]
    induction e using Sym2.ind with
    | _ a b =>
      simp [incidenceSet, graphOfEdgeList]
  rw [hinc, List.toFinset_card_of_nodup (hnodup.filter _), List.countP_eq_length_filter]
theorem exists_half_degree_partition_of_closed_isEulerian [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {r : W} (p : H.Walk r r)
    (hp : p.IsEulerian) (hlen : Even p.length) :
    ∃ (H₁ H₂ : SimpleGraph W) (_ : DecidableRel H₁.Adj) (_ : DecidableRel H₂.Adj),
      H₁ ⊔ H₂ = H ∧ Disjoint H₁ H₂ ∧
      (∀ x : W, H₁.degree x = H₂.degree x) ∧
      (∀ x : W, 2 * H₁.degree x = H.degree x) ∧
      (∀ x : W, 2 * H₂.degree x = H.degree x) := by
  have hperm : (evenEdges p ++ oddEdges p).Perm p.edges := perm_evenEdges_append_oddEdges p
  have hnodup_all : (evenEdges p ++ oddEdges p).Nodup := hperm.nodup_iff.mpr hp.isTrail.edges_nodup
  rw [List.nodup_append'] at hnodup_all
  obtain ⟨hnodup₁, hnodup₂, hdisj_list⟩ := hnodup_all
  have hsub₁ : ∀ e ∈ evenEdges p, e ∈ H.edgeSet := fun e he =>
    p.edges_subset_edgeSet (hperm.mem_iff.mp (List.mem_append_left _ he))
  have hsub₂ : ∀ e ∈ oddEdges p, e ∈ H.edgeSet := fun e he =>
    p.edges_subset_edgeSet (hperm.mem_iff.mp (List.mem_append_right _ he))
  let H₁ := graphOfEdgeList (evenEdges p) hsub₁
  let H₂ := graphOfEdgeList (oddEdges p) hsub₂
  refine ⟨H₁, H₂, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · ext x y
    simp only [sup_adj, H₁, H₂, graphOfEdgeList]
    rw [← List.mem_append, hperm.mem_iff, hp.mem_edges_iff, mem_edgeSet]
  · rw [disjoint_iff]
    ext x y
    simp only [inf_adj, bot_adj, H₁, H₂, graphOfEdgeList, iff_false, not_and]
    exact fun h1 h2 => hdisj_list h1 h2
  · intro x
    rw [degree_graphOfEdgeList _ _ hnodup₁, degree_graphOfEdgeList _ _ hnodup₂]
    exact countP_evenEdges_eq_oddEdges p hlen x
  · intro x
    have hdeg_eq : H₁.degree x = H₂.degree x := by
      rw [degree_graphOfEdgeList _ _ hnodup₁, degree_graphOfEdgeList _ _ hnodup₂]
      exact countP_evenEdges_eq_oddEdges p hlen x
    have hdeg_sum : H₁.degree x + H₂.degree x = H.degree x := by
      rw [degree_graphOfEdgeList _ _ hnodup₁, degree_graphOfEdgeList _ _ hnodup₂,
        ← List.countP_append, hperm.countP_eq, countP_edges_eq_card_filter hp.isTrail x,
        ← card_incidenceFinset_eq_degree, hp.edgesFinset_eq, H.incidenceFinset_eq_filter x]
    omega
  · intro x
    have hdeg_eq : H₁.degree x = H₂.degree x := by
      rw [degree_graphOfEdgeList _ _ hnodup₁, degree_graphOfEdgeList _ _ hnodup₂]
      exact countP_evenEdges_eq_oddEdges p hlen x
    have hdeg_sum : H₁.degree x + H₂.degree x = H.degree x := by
      rw [degree_graphOfEdgeList _ _ hnodup₁, degree_graphOfEdgeList _ _ hnodup₂,
        ← List.countP_append, hperm.countP_eq, countP_edges_eq_card_filter hp.isTrail x,
        ← card_incidenceFinset_eq_degree, hp.edgesFinset_eq, H.incidenceFinset_eq_filter x]
    omega
end AlternatingPartition
section SplitConstruction
variable {V : Type*}
def internalGraph (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u = c v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩
def crossingGraph (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u ≠ c v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩
instance instDecidableRelInternalGraph (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    DecidableRel (internalGraph G c).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ c u = c v))
instance instDecidableRelCrossingGraph (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    DecidableRel (crossingGraph G c).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ c u ≠ c v))
lemma internalGraph_le (G : SimpleGraph V) (c : V → Bool) : internalGraph G c ≤ G :=
  fun _ _ h => h.1
lemma crossingGraph_le (G : SimpleGraph V) (c : V → Bool) : crossingGraph G c ≤ G :=
  fun _ _ h => h.1
lemma degree_internal_add_crossing [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) (v : V) :
    (internalGraph G c).degree v + (crossingGraph G c).degree v = G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  have h1 : (internalGraph G c).neighborFinset v =
      (G.neighborFinset v).filter (fun w => c v = c w) := by
    ext w
    rw [mem_neighborFinset, mem_filter, mem_neighborFinset]
    rfl
  have h2 : (crossingGraph G c).neighborFinset v =
      (G.neighborFinset v).filter (fun w => ¬ c v = c w) := by
    ext w
    rw [mem_neighborFinset, mem_filter, mem_neighborFinset]
    rfl
  rw [h1, h2]
  exact Finset.card_filter_add_card_filter_not (fun w => c v = c w)
private lemma bool_beq_comm (a b : Bool) : (a == b) = (b == a) := by
  cases a <;> cases b <;> rfl
abbrev SplitVert [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :=
  { p : V × Bool // p.2 = false ∨ (internalGraph G c).degree p.1 = 2 }
private def crossVert [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    (v : V) : SplitVert G c :=
  ⟨(v, false), Or.inl rfl⟩
private def intVert [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    (v : V) (hv : (internalGraph G c).degree v = 2) : SplitVert G c :=
  ⟨(v, true), Or.inr hv⟩
private def splitEndpt [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    (isInt : Bool) (v : V) : SplitVert G c :=
  if h : isInt = true ∧ (internalGraph G c).degree v = 2 then
    ⟨(v, true), Or.inr h.2⟩
  else
    ⟨(v, false), Or.inl rfl⟩
@[simp]
private lemma splitEndpt_fst [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    (isInt : Bool) (v : V) : (splitEndpt G c isInt v).1.1 = v := by
  unfold splitEndpt
  split_ifs <;> rfl
private lemma splitEndpt_false [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) (v : V) :
    splitEndpt G c false v = crossVert G c v := by
  simp [splitEndpt, crossVert]
private lemma splitEndpt_true_of_eq_two [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) {v : V} (hv : (internalGraph G c).degree v = 2) :
    splitEndpt G c true v = intVert G c v hv := by
  simp [splitEndpt, intVert, hv]
private lemma splitEndpt_of_ne_two [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) (isInt : Bool) {v : V} (hv : (internalGraph G c).degree v ≠ 2) :
    splitEndpt G c isInt v = crossVert G c v := by
  simp [splitEndpt, crossVert, hv]
private def splitGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    SimpleGraph (SplitVert G c) where
  Adj x y := G.Adj x.1.1 y.1.1 ∧
    x = splitEndpt G c (c x.1.1 == c y.1.1) x.1.1 ∧
    y = splitEndpt G c (c x.1.1 == c y.1.1) y.1.1
  symm := ⟨fun x y h => by
    refine ⟨h.1.symm, ?_, ?_⟩
    · simpa [bool_beq_comm] using h.2.2
    · simpa [bool_beq_comm] using h.2.1⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.1.1 h.1⟩
private instance decRelSplitGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) :
    DecidableRel (splitGraph G c).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x.1.1 y.1.1 ∧
    x = splitEndpt G c (c x.1.1 == c y.1.1) x.1.1 ∧
    y = splitEndpt G c (c x.1.1 == c y.1.1) y.1.1))
private lemma splitGraph_adj_splitEndpt [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) {u v : V} (h : G.Adj u v) :
    (splitGraph G c).Adj (splitEndpt G c (c u == c v) u) (splitEndpt G c (c u == c v) v) := by
  simp [splitGraph, h]
private def projectSubgraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    (K : SimpleGraph (SplitVert G c)) : SimpleGraph V where
  Adj u v := K.Adj (splitEndpt G c (c u == c v) u) (splitEndpt G c (c u == c v) v)
  symm := ⟨fun u v h => by
    rw [bool_beq_comm]
    exact h.symm⟩
  loopless := ⟨fun u h => K.loopless.irrefl _ h⟩
private instance decRelProjectSubgraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) (K : SimpleGraph (SplitVert G c)) [DecidableRel K.Adj] :
    DecidableRel (projectSubgraph G c K).Adj :=
  fun u v => inferInstanceAs
    (Decidable (K.Adj (splitEndpt G c (c u == c v) u) (splitEndpt G c (c u == c v) v)))
private lemma projectSubgraph_splitGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) :
    projectSubgraph G c (splitGraph G c) = G := by
  ext u v
  simp [projectSubgraph, splitGraph]
private lemma projectSubgraph_sup [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) (K₁ K₂ : SimpleGraph (SplitVert G c)) :
    projectSubgraph G c (K₁ ⊔ K₂) = projectSubgraph G c K₁ ⊔ projectSubgraph G c K₂ := by
  ext u v
  simp [projectSubgraph]
private lemma projectSubgraph_disjoint [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) {K₁ K₂ : SimpleGraph (SplitVert G c)} (h : Disjoint K₁ K₂) :
    Disjoint (projectSubgraph G c K₁) (projectSubgraph G c K₂) := by
  rw [disjoint_iff] at h ⊢
  ext u v
  simp only [inf_adj, bot_adj, projectSubgraph, iff_false]
  intro h12
  have : (K₁ ⊓ K₂).Adj (splitEndpt G c (c u == c v) u) (splitEndpt G c (c u == c v) v) := h12
  rw [h] at this
  exact this
private lemma degree_projectSubgraph_of_ne_two [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) {K : SimpleGraph (SplitVert G c)} [DecidableRel K.Adj]
    (hK : K ≤ splitGraph G c) {u : V} (hu : (internalGraph G c).degree u ≠ 2) :
    (projectSubgraph G c K).degree u = K.degree (crossVert G c u) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v _ => splitEndpt G c (c u == c v) v) ?_ ?_ ?_
  · intro v hv
    rw [mem_neighborFinset] at hv ⊢
    dsimp [projectSubgraph] at hv
    rwa [splitEndpt_of_ne_two G c _ hu] at hv
  · intro v₁ _ v₂ _ h
    have := congrArg (fun x : SplitVert G c => x.1.1) h
    simpa using this
  · intro y hy
    rw [mem_neighborFinset] at hy
    have hH : (splitGraph G c).Adj (crossVert G c u) y := hK hy
    have hy_eq : y = splitEndpt G c (c u == c y.1.1) y.1.1 := hH.2.2
    refine ⟨y.1.1, ?_, hy_eq.symm⟩
    rw [mem_neighborFinset]
    dsimp [projectSubgraph]
    rw [splitEndpt_of_ne_two G c _ hu, ← hy_eq]
    exact hy
private lemma card_internal_neighbors_projectSubgraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    {K : SimpleGraph (SplitVert G c)} [DecidableRel K.Adj]
    (hK : K ≤ splitGraph G c) {u : V} (hu : (internalGraph G c).degree u = 2) :
    ((projectSubgraph G c K).neighborFinset u |>.filter (fun v => c u = c v)).card =
      K.degree (intVert G c u hu) := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v _ => splitEndpt G c true v) ?_ ?_ ?_
  · intro v hv
    rw [mem_filter, mem_neighborFinset] at hv
    rw [mem_neighborFinset]
    have hbeq : (c u == c v) = true := beq_iff_eq.mpr hv.2
    have h1 : K.Adj (splitEndpt G c (c u == c v) u) (splitEndpt G c (c u == c v) v) := hv.1
    rw [hbeq, splitEndpt_true_of_eq_two G c hu] at h1
    exact h1
  · intro v₁ _ v₂ _ h
    have := congrArg (fun x : SplitVert G c => x.1.1) h
    simpa using this
  · intro y hy
    rw [mem_neighborFinset] at hy
    have hH : (splitGraph G c).Adj (intVert G c u hu) y := hK hy
    have hbeq : (c u == c y.1.1) = true := by
      cases hval : (c u == c y.1.1) with
      | true => rfl
      | false =>
        have hxu := hH.2.1
        simp only [intVert, hval, splitEndpt_false, crossVert, Subtype.mk.injEq,
          Prod.mk.injEq] at hxu
        exact absurd hxu.2 (by decide)
    have hceq : c u = c y.1.1 := beq_iff_eq.mp hbeq
    have hy_eq : y = splitEndpt G c true y.1.1 := by
      simpa [intVert, hbeq] using hH.2.2
    refine ⟨y.1.1, ?_, hy_eq.symm⟩
    rw [mem_filter, mem_neighborFinset]
    refine ⟨?_, hceq⟩
    change K.Adj (splitEndpt G c (c u == c y.1.1) u) (splitEndpt G c (c u == c y.1.1) y.1.1)
    rw [hbeq, splitEndpt_true_of_eq_two G c hu, ← hy_eq]
    exact hy
private lemma card_crossing_neighbors_projectSubgraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    {K : SimpleGraph (SplitVert G c)} [DecidableRel K.Adj]
    (hK : K ≤ splitGraph G c) {u : V} (hu : (internalGraph G c).degree u = 2) :
    ((projectSubgraph G c K).neighborFinset u |>.filter (fun v => c u ≠ c v)).card =
      K.degree (crossVert G c u) := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v _ => splitEndpt G c false v) ?_ ?_ ?_
  · intro v hv
    rw [mem_filter, mem_neighborFinset] at hv
    rw [mem_neighborFinset]
    have hbeq : (c u == c v) = false := beq_eq_false_iff_ne.mpr hv.2
    have h1 : K.Adj (splitEndpt G c (c u == c v) u) (splitEndpt G c (c u == c v) v) := hv.1
    rw [hbeq, splitEndpt_false] at h1
    exact h1
  · intro v₁ _ v₂ _ h
    have := congrArg (fun x : SplitVert G c => x.1.1) h
    simpa using this
  · intro y hy
    rw [mem_neighborFinset] at hy
    have hH : (splitGraph G c).Adj (crossVert G c u) y := hK hy
    have hbeq : (c u == c y.1.1) = false := by
      cases hval : (c u == c y.1.1) with
      | false => rfl
      | true =>
        have hxu := hH.2.1
        simp only [crossVert, hval, splitEndpt_true_of_eq_two G c hu, intVert,
          Subtype.mk.injEq, Prod.mk.injEq] at hxu
        exact absurd hxu.2 (by decide)
    have hcne : c u ≠ c y.1.1 := beq_eq_false_iff_ne.mp hbeq
    have hy_eq : y = splitEndpt G c false y.1.1 := by
      simpa [crossVert, hbeq] using hH.2.2
    refine ⟨y.1.1, ?_, hy_eq.symm⟩
    rw [mem_filter, mem_neighborFinset]
    refine ⟨?_, hcne⟩
    change K.Adj (splitEndpt G c (c u == c y.1.1) u) (splitEndpt G c (c u == c y.1.1) y.1.1)
    rw [hbeq, splitEndpt_false, ← hy_eq]
    exact hy
private lemma degree_projectSubgraph_of_eq_two [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) {K : SimpleGraph (SplitVert G c)} [DecidableRel K.Adj]
    (hK : K ≤ splitGraph G c) {u : V} (hu : (internalGraph G c).degree u = 2) :
    (projectSubgraph G c K).degree u =
      K.degree (intVert G c u hu) + K.degree (crossVert G c u) := by
  rw [← card_internal_neighbors_projectSubgraph G c hK hu,
    ← card_crossing_neighbors_projectSubgraph G c hK hu,
    ← card_neighborFinset_eq_degree]
  exact (Finset.card_filter_add_card_filter_not (fun v => c u = c v)).symm
private lemma neighborFinset_projectSubgraph_splitGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) (u : V) :
    (projectSubgraph G c (splitGraph G c)).neighborFinset u = G.neighborFinset u := by
  ext v
  rw [mem_neighborFinset, mem_neighborFinset]
  simp [projectSubgraph, splitGraph]
private lemma splitGraph_degree_cross_of_ne_two [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) {u : V} (hu : (internalGraph G c).degree u ≠ 2) :
    (splitGraph G c).degree (crossVert G c u) = G.degree u := by
  rw [← degree_projectSubgraph_of_ne_two G c le_rfl hu, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree, neighborFinset_projectSubgraph_splitGraph]
private lemma splitGraph_degree_int [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) {u : V} (hu : (internalGraph G c).degree u = 2) :
    (splitGraph G c).degree (intVert G c u hu) = 2 := by
  rw [← card_internal_neighbors_projectSubgraph G c le_rfl hu,
    neighborFinset_projectSubgraph_splitGraph]
  have hfilt : (G.neighborFinset u).filter (fun v => c u = c v) =
      (internalGraph G c).neighborFinset u := by
    ext v
    rw [mem_filter, mem_neighborFinset, mem_neighborFinset]
    rfl
  rw [hfilt, card_neighborFinset_eq_degree, hu]
private lemma splitGraph_degree_cross_of_eq_two [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) (hreg : G.IsRegularOfDegree 4)
    {u : V} (hu : (internalGraph G c).degree u = 2) :
    (splitGraph G c).degree (crossVert G c u) = 2 := by
  rw [← card_crossing_neighbors_projectSubgraph G c le_rfl hu,
    neighborFinset_projectSubgraph_splitGraph]
  have hfilt : (G.neighborFinset u).filter (fun v => c u ≠ c v) =
      (crossingGraph G c).neighborFinset u := by
    ext v
    rw [mem_filter, mem_neighborFinset, mem_neighborFinset]
    rfl
  rw [hfilt, card_neighborFinset_eq_degree]
  have hsum := degree_internal_add_crossing G c u
  have h4 := hreg u
  omega
private lemma splitGraph_even_degree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) (hreg : G.IsRegularOfDegree 4) (x : SplitVert G c) :
    Even ((splitGraph G c).degree x) := by
  rcases x with ⟨⟨u, b⟩, hx⟩
  cases b with
  | false =>
    change Even ((splitGraph G c).degree (crossVert G c u))
    by_cases hu : (internalGraph G c).degree u = 2
    · rw [splitGraph_degree_cross_of_eq_two G c hreg hu]
      exact even_two
    · rw [splitGraph_degree_cross_of_ne_two G c hu, hreg u]
      exact ⟨2, rfl⟩
  | true =>
    have hu : (internalGraph G c).degree u = 2 := hx.resolve_left (by simp)
    change Even ((splitGraph G c).degree (intVert G c u hu))
    rw [splitGraph_degree_int G c hu]
    exact even_two
private lemma card_edgeFinset_splitGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) :
    (splitGraph G c).edgeFinset.card = G.edgeFinset.card := by
  refine Finset.card_bij (fun e _ => e.map (fun x : SplitVert G c => x.1.1)) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ x y =>
      simpa using he.1
  · intro e₁ he₁ e₂ he₂ heq
    rw [mem_edgeFinset] at he₁ he₂
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        rw [mem_edgeSet] at he₁ he₂
        rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hx : x₁ = x₂ := by rw [he₁.2.1, he₂.2.1, h1, h2]
          have hy : y₁ = y₂ := by rw [he₁.2.2, he₂.2.2, h1, h2]
          rw [hx, hy]
        · have hx : x₁ = y₂ := by rw [he₁.2.1, he₂.2.2, h1, h2, bool_beq_comm]
          have hy : y₁ = x₂ := by rw [he₁.2.2, he₂.2.1, h1, h2, bool_beq_comm]
          rw [hx, hy, Sym2.eq_swap]
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      refine ⟨s(splitEndpt G c (c u == c v) u, splitEndpt G c (c u == c v) v), ?_, ?_⟩
      · rw [mem_edgeFinset]
        exact splitGraph_adj_splitEndpt G c he
      · simp
private lemma even_card_edgeFinset_splitGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) (hreg : G.IsRegularOfDegree 4) :
    Even (splitGraph G c).edgeFinset.card := by
  rw [card_edgeFinset_splitGraph]
  have hsum := G.sum_degrees_eq_twice_card_edges
  have h4 : ∑ v : V, G.degree v = 4 * Fintype.card V := by
    simp [hreg.degree_eq, mul_comm]
  rw [h4] at hsum
  exact ⟨Fintype.card V, by omega⟩
private lemma splitGraph_connected [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool)
    (hacyc : (internalGraph G c).IsAcyclic) (hcross : (crossingGraph G c).Connected) :
    (splitGraph G c).Connected := by
  have : Nonempty (SplitVert G c) := ⟨crossVert G c hcross.nonempty.some⟩
  let fCross : crossingGraph G c →g splitGraph G c :=
    { toFun := crossVert G c
      map_rel' := fun {u v} h => by
        have hbeq : (c u == c v) = false := beq_eq_false_iff_ne.mpr h.2
        refine ⟨h.1, ?_, ?_⟩ <;> simp [crossVert, hbeq, splitEndpt_false] }
  let fInt : internalGraph G c →g splitGraph G c :=
    { toFun := splitEndpt G c true
      map_rel' := fun {u v} h => by
        have hbeq : (c u == c v) = true := beq_iff_eq.mpr h.2
        simpa [hbeq] using splitGraph_adj_splitEndpt G c h.1 }
  have htoCross : ∀ x : SplitVert G c, ∃ w : V, (splitGraph G c).Reachable x (crossVert G c w) := by
    rintro ⟨⟨u, b⟩, hx⟩
    cases b with
    | false =>
      exact ⟨u, Reachable.refl _⟩
    | true =>
      have hu : (internalGraph G c).degree u = 2 := hx.resolve_left (by simp)
      let C := (internalGraph G c).connectedComponentMk u
      have htree : C.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent C
      have hu_pos : 0 < (internalGraph G c).degree u := by omega
      obtain ⟨v, huv⟩ := ((internalGraph G c).degree_pos_iff_exists_adj u).mp hu_pos
      have : Nontrivial C.supp := by
        refine ⟨⟨u, rfl⟩, ⟨v, ConnectedComponent.sound huv.symm.reachable⟩, ?_⟩
        intro heq
        exact huv.ne (congrArg Subtype.val heq)
      classical
      obtain ⟨w, hw_deg⟩ := htree.exists_vert_degree_one_of_nontrivial
      have hw_deg_int : (internalGraph G c).degree w.1 = 1 := by
        rw [← hw_deg, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        refine Finset.card_bij
          (fun z hz => ⟨z, by
            have hadj : (internalGraph G c).Adj w.1 z := (mem_neighborFinset _ _ _).mp hz
            exact (ConnectedComponent.sound hadj.symm.reachable).trans w.2⟩)
          ?_ ?_ ?_
        · intro z hz
          rw [mem_neighborFinset] at hz ⊢
          exact hz
        · intro z₁ _ z₂ _ h
          exact congrArg Subtype.val h
        · intro z hz
          rw [mem_neighborFinset] at hz
          exact ⟨z.1, (mem_neighborFinset _ _ _).mpr hz, Subtype.ext rfl⟩
      have hw_ne2 : (internalGraph G c).degree w.1 ≠ 2 := by omega
      have hreach_int : (internalGraph G c).Reachable u w.1 :=
        ConnectedComponent.exact w.2.symm
      have hreach_H : (splitGraph G c).Reachable (fInt u) (fInt w.1) :=
        hreach_int.map fInt
      refine ⟨w.1, ?_⟩
      have hfu : fInt u = ⟨(u, true), hx⟩ := by
        simp [fInt, splitEndpt, hu]
      have hfw : fInt w.1 = crossVert G c w.1 := splitEndpt_of_ne_two G c true hw_ne2
      rwa [hfu, hfw] at hreach_H
  refine Connected.mk fun x y => ?_
  obtain ⟨u, hxu⟩ := htoCross x
  obtain ⟨v, hyv⟩ := htoCross y
  have huv : (splitGraph G c).Reachable (crossVert G c u) (crossVert G c v) :=
    (hcross u v).map fCross
  exact hxu.trans (huv.trans hyv.symm)
end SplitConstruction
section MainTheorems
variable {V : Type*}
theorem exists_two_factor_partition_of_bipartition [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    (hreg : G.IsRegularOfDegree 4)
    (hacyc : (internalGraph G c).IsAcyclic)
    (hdeg_int : ∀ v : V, (internalGraph G c).degree v ≤ 2)
    (hcross : (crossingGraph G c).Connected) :
    ∃ (F₁ F₂ : SimpleGraph V),
      F₁ ⊔ F₂ = G ∧
      Disjoint F₁ F₂ ∧
      (∀ [F₁.LocallyFinite], F₁.IsRegularOfDegree 2) ∧
      (∀ [F₂.LocallyFinite], F₂.IsRegularOfDegree 2) ∧
      (∀ u v w : V, v ≠ w →
        (internalGraph G c).Adj u v → (internalGraph G c).Adj u w →
        ¬ (F₁.Adj u v ∧ F₁.Adj u w) ∧ ¬ (F₂.Adj u v ∧ F₂.Adj u w)) := by
  let H := splitGraph G c
  have hconn : H.Connected := splitGraph_connected G c hacyc hcross
  have heven : ∀ x, Even (H.degree x) := splitGraph_even_degree G c hreg
  obtain ⟨r, p, hp⟩ := exists_closed_isEulerian H hconn heven
  have hplen : Even p.length := by
    rw [IsEulerian.length_eq_card_edgeFinset hp]
    exact even_card_edgeFinset_splitGraph G c hreg
  obtain ⟨H₁, H₂, _, _, hsup, hdisj, _, hdeg₁, hdeg₂⟩ :=
    exists_half_degree_partition_of_closed_isEulerian H p hp hplen
  have hH₁_le : H₁ ≤ H := hsup ▸ le_sup_left
  have hH₂_le : H₂ ≤ H := hsup ▸ le_sup_right
  let F₁ := projectSubgraph G c H₁
  let F₂ := projectSubgraph G c H₂
  have hF₁_deg : ∀ v : V, F₁.degree v = 2 := by
    intro v
    by_cases hv : (internalGraph G c).degree v = 2
    · rw [degree_projectSubgraph_of_eq_two G c hH₁_le hv]
      have h1 := hdeg₁ (intVert G c v hv)
      have h2 := hdeg₁ (crossVert G c v)
      rw [splitGraph_degree_int G c hv] at h1
      rw [splitGraph_degree_cross_of_eq_two G c hreg hv] at h2
      omega
    · rw [degree_projectSubgraph_of_ne_two G c hH₁_le hv]
      have h1 := hdeg₁ (crossVert G c v)
      rw [splitGraph_degree_cross_of_ne_two G c hv, hreg v] at h1
      omega
  have hF₂_deg : ∀ v : V, F₂.degree v = 2 := by
    intro v
    by_cases hv : (internalGraph G c).degree v = 2
    · rw [degree_projectSubgraph_of_eq_two G c hH₂_le hv]
      have h1 := hdeg₂ (intVert G c v hv)
      have h2 := hdeg₂ (crossVert G c v)
      rw [splitGraph_degree_int G c hv] at h1
      rw [splitGraph_degree_cross_of_eq_two G c hreg hv] at h2
      omega
    · rw [degree_projectSubgraph_of_ne_two G c hH₂_le hv]
      have h1 := hdeg₂ (crossVert G c v)
      rw [splitGraph_degree_cross_of_ne_two G c hv, hreg v] at h1
      omega
  refine ⟨F₁, F₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← projectSubgraph_sup, hsup, projectSubgraph_splitGraph]
  · exact projectSubgraph_disjoint G c hdisj
  · intro inst v
    have h := hF₁_deg v
    rw [← card_neighborSet_eq_degree] at h ⊢
    convert h
  · intro inst v
    have h := hF₂_deg v
    rw [← card_neighborSet_eq_degree] at h ⊢
    convert h
  · intro u v w hvw huv huw
    have h2le : 2 ≤ (internalGraph G c).degree u := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : ({v, w} : Finset V) ⊆ (internalGraph G c).neighborFinset u := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> simpa
      calc 2 = ({v, w} : Finset V).card := (Finset.card_pair hvw).symm
        _ ≤ ((internalGraph G c).neighborFinset u).card := Finset.card_le_card hsub
    have hu2 : (internalGraph G c).degree u = 2 := le_antisymm (hdeg_int u) h2le
    have hcard₁ : ((F₁.neighborFinset u).filter (fun z => c u = c z)).card = 1 := by
      rw [card_internal_neighbors_projectSubgraph G c hH₁_le hu2]
      have h1 := hdeg₁ (intVert G c u hu2)
      rw [splitGraph_degree_int G c hu2] at h1
      omega
    have hcard₂ : ((F₂.neighborFinset u).filter (fun z => c u = c z)).card = 1 := by
      rw [card_internal_neighbors_projectSubgraph G c hH₂_le hu2]
      have h2 := hdeg₂ (intVert G c u hu2)
      rw [splitGraph_degree_int G c hu2] at h2
      omega
    constructor
    · rintro ⟨hv1, hw1⟩
      have hsub : ({v, w} : Finset V) ⊆ (F₁.neighborFinset u).filter (fun z => c u = c z) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hv1, huv.2⟩
        · exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hw1, huw.2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hvw, hcard₁] at hle
      omega
    · rintro ⟨hv2, hw2⟩
      have hsub : ({v, w} : Finset V) ⊆ (F₂.neighborFinset u).filter (fun z => c u = c z) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hv2, huv.2⟩
        · exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hw2, huw.2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hvw, hcard₂] at hle
      omega
private lemma induce_isCycle_of_internal_isCycle {G : SimpleGraph V} {c : V → Bool} {b : Bool}
    {u : V} (hcu : c u = b) {p : (internalGraph G c).Walk u u} (hp : p.IsCycle) :
    ∃ q : (G.induce {v | c v = b}).Walk ⟨u, hcu⟩ ⟨u, hcu⟩, q.IsCycle := by
  have hconst : ∀ x ∈ p.support, c x = b := by
    have hwalk : ∀ {a d : V} (q : (internalGraph G c).Walk a d),
        ∀ x ∈ q.support, c x = c a := by
      intro a d q
      induction q with
      | nil =>
        intro x hx
        rw [Walk.mem_support_nil_iff.mp hx]
      | @cons a d e hadj q ih =>
        intro x hx
        rw [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · rfl
        · exact (ih x hx).trans hadj.2.symm
    intro x hx
    exact (hwalk p x hx).trans hcu
  let pG : G.Walk u u := p.mapLe (internalGraph_le G c)
  have hpG_supp : ∀ x ∈ pG.support, x ∈ ({v | c v = b} : Set V) := by
    intro x hx
    rw [Walk.support_mapLe_eq_support] at hx
    exact hconst x hx
  let q : (G.induce {v | c v = b}).Walk ⟨u, hcu⟩ ⟨u, hcu⟩ := pG.induce {v | c v = b} hpG_supp
  have hmap : q.map (Embedding.induce {v | c v = b}).toHom = pG := Walk.map_induce pG hpG_supp
  refine ⟨q, ?_⟩
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, ?_, ?_⟩
  · refine List.Nodup.of_map (Sym2.map (Embedding.induce (G := G) {v | c v = b}).toHom) ?_
    rw [← Walk.edges_map, hmap]
    exact (Walk.edges_mapLe_eq_edges (internalGraph_le G c) p).symm ▸ hp.isTrail.edges_nodup
  · intro hnil
    have hlen := congrArg Walk.length hmap
    rw [Walk.length_map, hnil, Walk.length_nil] at hlen
    have hplen : p.length = 0 := by simpa [pG, Walk.length_mapLe] using hlen.symm
    exact hp.not_nil (Walk.length_eq_zero_iff.mp hplen)
  · refine List.Nodup.of_map (Embedding.induce (G := G) {v | c v = b}).toHom ?_
    rw [List.map_tail, ← Walk.support_map, hmap]
    exact congrArg List.tail (Walk.support_mapLe_eq_support (internalGraph_le G c) p) ▸ hp.support_nodup
lemma internalGraph_isAcyclic_iff_induce (G : SimpleGraph V) (c : V → Bool) :
    (internalGraph G c).IsAcyclic ↔
      (G.induce {v | c v = true}).IsAcyclic ∧ (G.induce {v | c v = false}).IsAcyclic := by
  constructor
  · intro h
    constructor
    · let fT : G.induce {v | c v = true} →g internalGraph G c :=
        ⟨Subtype.val, fun {u v} huv => ⟨huv, u.2.trans v.2.symm⟩⟩
      exact h.comap fT Subtype.val_injective
    · let fF : G.induce {v | c v = false} →g internalGraph G c :=
        ⟨Subtype.val, fun {u v} huv => ⟨huv, u.2.trans v.2.symm⟩⟩
      exact h.comap fF Subtype.val_injective
  · rintro ⟨ht, hf⟩ u p hp
    cases hcu : c u with
    | true =>
      obtain ⟨q, hq⟩ := induce_isCycle_of_internal_isCycle hcu hp
      exact ht q hq
    | false =>
      obtain ⟨q, hq⟩ := induce_isCycle_of_internal_isCycle hcu hp
      exact hf q hq
lemma degree_internalGraph_eq_degree_induce [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) (b : Bool) (u : {v : V // c v = b}) :
    (internalGraph G c).degree u.1 = (G.induce {v | c v = b}).degree u := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun w hw => ⟨w, ((mem_neighborFinset _ _ _).mp hw).2.symm.trans u.2⟩) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hw.1
  · intro w₁ _ w₂ _ h
    exact congrArg Subtype.val h
  · intro w hw
    rw [mem_neighborFinset] at hw
    refine ⟨w.1, ?_, Subtype.ext rfl⟩
    rw [mem_neighborFinset]
    exact ⟨hw, u.2.trans w.2.symm⟩
private lemma degree_internalGraph_eq_degree_induce_set [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)] (u : S) :
    (internalGraph G (fun v => decide (v ∈ S))).degree u.1 = (G.induce S).degree u := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun w hw => ⟨w, by
      have h := ((mem_neighborFinset _ _ _).mp hw).2
      simpa [u.2] using h.symm⟩) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hw.1
  · intro w₁ _ w₂ _ h
    exact congrArg Subtype.val h
  · intro w hw
    rw [mem_neighborFinset] at hw
    refine ⟨w.1, ?_, Subtype.ext rfl⟩
    rw [mem_neighborFinset]
    exact ⟨hw, by simp [u.2, w.2]⟩
private lemma degree_internalGraph_eq_degree_induce_compl [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)] (u : (Sᶜ : Set V)) :
    (internalGraph G (fun v => decide (v ∈ S))).degree u.1 = (G.induce Sᶜ).degree u := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun w hw => ⟨w, by
      have h := ((mem_neighborFinset _ _ _).mp hw).2
      have hu : u.1 ∉ S := u.2
      simpa [hu] using h.symm⟩) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hw.1
  · intro w₁ _ w₂ _ h
    exact congrArg Subtype.val h
  · intro w hw
    rw [mem_neighborFinset] at hw
    refine ⟨w.1, ?_, Subtype.ext rfl⟩
    rw [mem_neighborFinset]
    have hu : u.1 ∉ S := u.2
    have hw' : w.1 ∉ S := w.2
    exact ⟨hw, by simp [hu, hw']⟩
theorem exists_two_factor_partition_of_induced_forests [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)]
    (hreg : G.IsRegularOfDegree 4)
    (hacycS : (G.induce S).IsAcyclic)
    (hacycSc : (G.induce Sᶜ).IsAcyclic)
    (hmaxS : (G.induce S).maxDegree ≤ 2)
    (hmaxSc : (G.induce Sᶜ).maxDegree ≤ 2)
    (hcross : (crossingGraph G (fun v => decide (v ∈ S))).Connected) :
    ∃ (F₁ F₂ : SimpleGraph V),
      F₁ ⊔ F₂ = G ∧
      Disjoint F₁ F₂ ∧
      (∀ [F₁.LocallyFinite], F₁.IsRegularOfDegree 2) ∧
      (∀ [F₂.LocallyFinite], F₂.IsRegularOfDegree 2) ∧
      (∀ u v w : V, v ≠ w →
        G.Adj u v → G.Adj u w →
        ((u ∈ S ∧ v ∈ S ∧ w ∈ S) ∨ (u ∉ S ∧ v ∉ S ∧ w ∉ S)) →
        ¬ (F₁.Adj u v ∧ F₁.Adj u w) ∧ ¬ (F₂.Adj u v ∧ F₂.Adj u w)) := by
  let c : V → Bool := fun v => decide (v ∈ S)
  have hsetT : {v : V | c v = true} = S := by
    ext v
    simp [c]
  have hsetF : {v : V | c v = false} = Sᶜ := by
    ext v
    simp [c]
  have hacyc : (internalGraph G c).IsAcyclic := by
    rw [internalGraph_isAcyclic_iff_induce]
    exact ⟨hsetT ▸ hacycS, hsetF ▸ hacycSc⟩
  have hdeg_int : ∀ v : V, (internalGraph G c).degree v ≤ 2 := by
    intro v
    by_cases hv : v ∈ S
    · rw [degree_internalGraph_eq_degree_induce_set G S ⟨v, hv⟩]
      exact (degree_le_maxDegree (G.induce S) ⟨v, hv⟩).trans hmaxS
    · rw [degree_internalGraph_eq_degree_induce_compl G S ⟨v, hv⟩]
      exact (degree_le_maxDegree (G.induce Sᶜ) ⟨v, hv⟩).trans hmaxSc
  obtain ⟨F₁, F₂, hsup, hdisj, hreg₁, hreg₂, hsep⟩ :=
    exists_two_factor_partition_of_bipartition G c hreg hacyc hdeg_int hcross
  refine ⟨F₁, F₂, hsup, hdisj, hreg₁, hreg₂, ?_⟩
  intro u v w hvw huv huw hsame
  have hcu_v : c u = c v := by
    rcases hsame with ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩ <;> simp [c, hu, hv]
  have hcu_w : c u = c w := by
    rcases hsame with ⟨hu, _, hw⟩ | ⟨hu, _, hw⟩ <;> simp [c, hu, hw]
  exact hsep u v w hvw ⟨huv, hcu_v⟩ ⟨huw, hcu_w⟩
lemma crossingGraph_decide_adj (G : SimpleGraph V) (S : Set V) [DecidablePred (· ∈ S)] (u v : V) :
    (crossingGraph G (fun x => decide (x ∈ S))).Adj u v ↔ G.Adj u v ∧ (u ∈ S ↔ v ∉ S) := by
  change (G.Adj u v ∧ decide (u ∈ S) ≠ decide (v ∈ S)) ↔ G.Adj u v ∧ (u ∈ S ↔ v ∉ S)
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
lemma mem_opposite_factors_of_not_same {G F₁ F₂ : SimpleGraph V}
    (hsup : F₁ ⊔ F₂ = G) {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w)
    (hsep : ¬ (F₁.Adj u v ∧ F₁.Adj u w) ∧ ¬ (F₂.Adj u v ∧ F₂.Adj u w)) :
    (F₁.Adj u v ∧ F₂.Adj u w) ∨ (F₂.Adj u v ∧ F₁.Adj u w) := by
  have hv : F₁.Adj u v ∨ F₂.Adj u v := by
    rw [← hsup] at huv
    exact huv
  have hw : F₁.Adj u w ∨ F₂.Adj u w := by
    rw [← hsup] at huw
    exact huw
  tauto
end MainTheorems
end Kostochka
end
section -- FourFactors
namespace Kostochka.Cut
open SimpleGraph Finset
theorem fourFactors {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (reg : G.IsRegularOfDegree 4)
    (initial : ∃ c : V → Bool, ∀ b, (G.induce {v | c v = b}).IsAcyclic) :
    ∃ (c : V → Bool) (F₁ F₂ : SimpleGraph V), ForestCut G c ∧
      F₁ ⊔ F₂ = G ∧ Disjoint F₁ F₂ ∧
      (∀ [F₁.LocallyFinite], F₁.IsRegularOfDegree 2) ∧
      (∀ [F₂.LocallyFinite], F₂.IsRegularOfDegree 2) ∧
      ∀ u v w, v ≠ w → c u = c v → c u = c w →
        ¬ (F₁.Adj u v ∧ F₁.Adj u w) ∧ ¬ (F₂.Adj u v ∧ F₂.Adj u w) := by
  classical
  obtain ⟨c₀,h₀⟩ := initial
  obtain ⟨c, hr, hb, hc⟩ := forest_cut_with_connected_cross_edges G
    ⟨c₀,(forestCut_iff_induce G c₀).mpr h₀⟩ (fun v => (reg v).le)
  have acyc : (internalGraph G c).IsAcyclic := by
    obtain ⟨r, h⟩ := hr
    apply isAcyclic_of_leafOrder _ (r := r)
    intro v x y vx vy rx ry
    apply Finset.card_le_one.mp (h v)
    · exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr vx.1,vx.2.symm,rx⟩
    · exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr vy.1,vy.2.symm,ry⟩
  have internal (v) : (internalGraph G c).degree v ≤ 2 := by
    have eqn : (internalGraph G c).neighborFinset v = (G.neighborFinset v).filter (fun w => c w = c v) := by
      ext w
      simp only [mem_neighborFinset, mem_filter]
      change _ ∧ c v = c w ↔ _ ∧ c w = c v
      exact and_congr_right fun _ => eq_comm
    simpa only [← card_neighborFinset_eq_degree, eqn] using (show _ from hb v)
  have cx : (crossingGraph G c).Connected := by
    have := conn.nonempty
    refine { preconnected := ?_ }
    intro x y
    obtain ⟨p⟩ := conn.preconnected x y
    induction p with
    | nil => exact Reachable.refl _
    | cons h _ ih => exact (hc _ _ h).trans ih
  obtain ⟨F₁,F₂,hs,hd,h₁,h₂,hboth⟩ := exists_two_factor_partition_of_bipartition G c reg acyc internal cx
  have sub₁ : F₁ ≤ G := hs ▸ le_sup_left
  have sub₂ : F₂ ≤ G := hs ▸ le_sup_right
  refine ⟨c,F₁,F₂,hr,hs,hd,@h₁,@h₂,?_⟩
  intro u v w hne hv hw
  constructor
  · rintro ⟨h₃,h₄⟩
    exact (hboth u v w hne ⟨sub₁ h₃,hv⟩ ⟨sub₁ h₄,hw⟩).1 ⟨h₃,h₄⟩
  · rintro ⟨h₃,h₄⟩
    exact (hboth u v w hne ⟨sub₂ h₃,hv⟩ ⟨sub₂ h₄,hw⟩).2 ⟨h₃,h₄⟩
end Kostochka.Cut
end
section -- DegreeFourPaths
namespace Kostochka.Path
abbrev Color := Fin 3
inductive Extension : Color → List (Option Color) → Color → Prop where
  | nil (a : Color) : Extension a [] a
  | cons {a b t : Color} {v : Option Color} {vs : List (Option Color)}
      (distinct : a ≠ t) (incoming : v ≠ some a) (outgoing : v ≠ some t)
      (rest : Extension t vs b) : Extension a (v :: vs) b
theorem append {a b c : Color} {s t : List (Option Color)}
    (hs : Extension a s b) (ht : Extension b t c) : Extension a (s ++ t) c := by
  induction hs with
  | nil => exact ht
  | cons hne ha hb _ ih => exact .cons hne ha hb (ih ht)
private theorem third (x y : Color) : ∃ z : Color, z ≠ x ∧ z ≠ y := by decide +revert
private theorem forced {a b c d : Color} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : a = d := by decide +revert
theorem Extension.split {a b : Color} (s t : List (Option Color))
    (h : Extension a (s ++ t) b) : ∃ c, Extension a s c ∧ Extension c t b := by
  induction s generalizing a with
  | nil => exact ⟨a, .nil _, h⟩
  | cons v s ih =>
    cases h with
    | cons ha hb hc ht =>
      obtain ⟨c, h₁, h₂⟩ := ih ht
      exact ⟨c, .cons ha hb hc h₁, h₂⟩
theorem Extension.rotate {a : Color} {vs : List (Option Color)} (h : Extension a vs a)
    {ws : List (Option Color)} (r : List.IsRotated vs ws) : ∃ b, Extension b ws b := by
  obtain ⟨k,rfl⟩ := r
  let n := k % vs.length
  have eq : vs.take n ++ vs.drop n = vs := List.take_append_drop _ _
  obtain ⟨b,h₁,h₂⟩ := Extension.split (vs.take n) (vs.drop n) (eq.symm ▸ h)
  exact ⟨b, List.rotate_eq_drop_append_take_mod.symm ▸ append h₂ h₁⟩
theorem Extension.edgeColors {a b : Color} {vs : List (Option Color)} (h : Extension a vs b) :
    ∃ f : ℕ → Color, f 0 = a ∧ f vs.length = b ∧
      ∀ i (hi : i < vs.length), f i ≠ f (i + 1) ∧
        vs[i] ≠ some (f i) ∧ vs[i] ≠ some (f (i+1)) := by
  induction h with
  | nil a => exact ⟨fun _ => a, rfl, rfl, by simp⟩
  | @cons a b t v vs hne ha ht h ih =>
    obtain ⟨f, hf0, hfl, hf⟩ := ih
    let g : ℕ → Color := fun n => Nat.casesOn n a f
    refine ⟨g, rfl, hfl, fun i hi => ?_⟩
    cases i with
    | zero => simpa [g,hf0] using And.intro hne (And.intro ha ht)
    | succ i => exact hf i (by simpa using hi)
theorem Extension.cyclicColors {a : Color} {vs : List (Option Color)}
    (h : Extension a vs a) : ∃ f : Fin vs.length → Color,
      ∀ i : Fin vs.length,
        let j : Fin vs.length := ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        f i ≠ f j ∧ vs[i.val] ≠ some (f i) ∧ vs[i.val] ≠ some (f j) := by
  obtain ⟨f, hf0, hfl, hf⟩ := h.edgeColors
  refine ⟨fun i => f i.val, fun i => ?_⟩
  have he : f ((i.val + 1) % vs.length) = f (i.val + 1) := by
    by_cases hlast : i.val + 1 = vs.length
    · simp [hlast, hf0, hfl]
    · rw [Nat.mod_eq_of_lt (by omega)]
  simpa only [he] using hf i.val i.isLt
inductive Gap where
  | one
  | extra (rest : Gap)
  | mark (c : Color) (rest : Gap)
def Gap.vertices : Gap → List (Option Color)
  | .one => [none]
  | .extra s => none :: s.vertices
  | .mark c s => none :: some c :: s.vertices
def Gap.resets (a : Color) : Gap → Prop
  | .one => False
  | .extra _ => True
  | .mark c s => a = c ∨ s.resets a
theorem gap_iff (cs : Gap) (a b : Color) :
    Extension a cs.vertices b ↔ a ≠ b ∨ cs.resets a := by
  induction cs generalizing a b with
  | one =>
    constructor
    · intro h
      cases h with
      | cons hd _ _ htail => cases htail; exact Or.inl hd
    · intro h
      have hn : a ≠ b := by simpa [Gap.resets] using h
      exact .cons hn (by simp) (by simp) (.nil _)
  | extra cs ih =>
    refine ⟨fun _ => .inr trivial, fun _ => ?_⟩
    obtain ⟨d, hda, hdb⟩ := third a b
    exact .cons hda.symm (by simp) (by simp) ((ih _ _).mpr (.inl hdb))
  | mark c cs ih =>
    constructor
    · intro h
      cases h with
      | @cons _ _ t _ _ hat _ _ h =>
        cases h with
        | @cons _ _ d _ _ htd hct hcd htail =>
          by_cases hac : a = c
          · exact .inr (.inl hac)
          · have had := forced hat hac (by simpa [eq_comm] using hct) htd
                (by simpa using hcd)
            subst d
            rcases (ih _ _).mp htail with h | h
            · exact .inl h
            · exact .inr (.inr h)
    · intro h
      by_cases hac : a = c
      · subst c
        obtain ⟨d, hda, hdb⟩ := third a b
        obtain ⟨t, hta, htd⟩ := third a d
        exact .cons hta.symm (by simp) (by simp)
          (.cons htd (by simpa using hta.symm) (by simpa using hda.symm)
            ((ih _ _).mpr (.inl hdb)))
      · obtain ⟨t, hta, htc⟩ := third a c
        have hnext : a ≠ b ∨ cs.resets a := by simpa [Gap.resets, hac] using h
        exact .cons hta.symm (by simp) (by simp)
          (.cons hta (by simpa using htc.symm) (by simpa using Ne.symm hac)
            ((ih _ _).mpr hnext))
structure Pair where
  left : Color
  right : Color
  ne : left ≠ right
def Pair.vertices (p : Pair) : List (Option Color) := [some p.left, some p.right]
theorem pair_extension (p : Pair) : Extension p.right p.vertices p.left := by
  obtain ⟨z, hzl, hzr⟩ := third p.left p.right
  exact .cons hzr.symm (by simpa using p.ne) (by simpa using hzl.symm)
    (.cons hzl (by simpa using hzr.symm) (by simpa using p.ne.symm) (.nil _))
def between (last : Gap) : List (Gap × Pair) → List (Option Color)
  | [] => last.vertices
  | (g, p) :: ps => g.vertices ++ (p.vertices ++ between last ps)
def canClose (last : Gap) (target : Color) (fromColor : Color) : List (Gap × Pair) → Prop
  | [] => fromColor ≠ target ∨ last.resets fromColor
  | (g, p) :: ps => (fromColor ≠ p.right ∨ g.resets fromColor) ∧
      canClose last target p.left ps
private theorem between_extension (last : Gap) (target a : Color) (ps : List (Gap × Pair))
    (h : canClose last target a ps) : Extension a (between last ps) target := by
  induction ps generalizing a with
  | nil => exact (gap_iff _ _ _).mpr h
  | cons head tail ih =>
    obtain ⟨g, p⟩ := head
    exact append ((gap_iff _ _ _).mpr h.1) (append (pair_extension p) (ih _ h.2))
theorem cycle_paired (p : Pair) (gaps : List (Gap × Pair)) (last : Gap)
    (h : canClose last p.right p.left gaps) :
    Extension p.right (p.vertices ++ between last gaps) p.right :=
  append (pair_extension p) (between_extension _ _ _ _ h)
theorem cycle_isolated (v : Option Color) (g : Gap) :
    ∃ a, Extension a (v :: g.vertices) a := by
  have h : ∃ a b : Color, a ≠ b ∧ v ≠ some a ∧ v ≠ some b := by
    cases v with
    | none => exact ⟨0, 1, by decide, by simp, by simp⟩
    | some c =>
      obtain ⟨a, hac, _⟩ := third c c
      obtain ⟨b, hba, hbc⟩ := third a c
      exact ⟨a, b, hba.symm, by simpa using hac.symm, by simpa using hbc.symm⟩
  obtain ⟨a, b, hab, h1, h2⟩ := h
  exact ⟨a, .cons hab h1 h2 ((gap_iff _ _ _).mpr (.inl hab.symm))⟩
end Kostochka.Path
end
section -- DegreeFourLayout
namespace Kostochka.Four
variable {V : Type}
inductive VertexGap (V : Type) where
  | one (v : V)
  | extra (v : V) (s : VertexGap V)
  | mark (v w : V) (s : VertexGap V)
def VertexGap.tags : VertexGap V → List (V × Bool)
  | .one v => [(v,false)]
  | .extra v s => (v,false) :: s.tags
  | .mark v w s => (v,false) :: (w,true) :: s.tags
def VertexGap.colors (c : V → Path.Color) : VertexGap V → Path.Gap
  | .one _ => .one
  | .extra _ s => .extra (s.colors c)
  | .mark _ w s => .mark (c w) (s.colors c)
def paint (c : V → Path.Color) (x : V × Bool) : Option Path.Color := if x.2 then some (c x.1) else none
theorem VertexGap.paint_tags (c : V → Path.Color) (s : VertexGap V) :
    s.tags.map (paint c) = (s.colors c).vertices := by
  induction s <;> simp_all [tags, paint, colors, Path.Gap.vertices]
abbrev PairV (V : Type) := V × V
abbrev Block (V : Type) := VertexGap V × PairV V
def pairTags (p : PairV V) : List (V × Bool) := [(p.1,true),(p.2,true)]
def restTags (last : VertexGap V) : List (Block V) → List (V × Bool)
  | [] => last.tags
  | (g,p) :: bs => g.tags ++ (pairTags p ++ restTags last bs)
inductive Layout (V : Type) where
  | isolated (v : V × Bool) (s : VertexGap V)
  | paired (p : PairV V) (bs : List (Block V)) (last : VertexGap V)
def Layout.tags : Layout V → List (V × Bool)
  | .isolated v s => v :: s.tags
  | .paired p bs last => pairTags p ++ restTags last bs
def Layout.pairs : Layout V → List (PairV V)
  | .isolated _ _ => []
  | .paired p bs _ => p :: bs.map Prod.snd
def mateList (closing : V) (left : V) : List (Block V) → List (PairV V)
  | [] => [(left,closing)]
  | (_, (a,b)) :: bs => (left,b) :: mateList closing a bs
def Layout.mates : Layout V → List (PairV V)
  | .isolated _ _ => []
  | .paired p bs _ => mateList p.2 p.1 bs
def ends (ps : List (PairV V)) : List V := ps.flatMap fun p => [p.1,p.2]
private theorem mates_perm (r l : V) (bs : List (Block V)) :
    (ends (mateList r l bs)).Perm (l :: r :: ends (bs.map Prod.snd)) := by
  induction bs generalizing l with
  | nil => exact .refl _
  | cons b bs ih =>
    rcases b with ⟨g,u,v⟩
    change (l :: v :: ends (mateList r u bs)).Perm (l :: r :: u :: v :: ends (bs.map Prod.snd))
    apply List.Perm.cons
    refine ((ih u).cons v).trans ?_
    exact ((List.Perm.swap _ _ _).cons _).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))
theorem Layout.ends_mates_perm_pairs (L : Layout V) : (ends L.mates).Perm (ends L.pairs) := by
  cases L with
  | isolated => exact .refl _
  | paired p bs last => exact mates_perm p.2 p.1 bs
private theorem pairEnds_sublist (last : VertexGap V) (bs : List (Block V)) :
    (ends (bs.map Prod.snd)).Sublist ((restTags last bs).map Prod.fst) := by
  induction bs with
  | nil => exact List.nil_sublist _
  | cons b bs ih =>
    obtain ⟨g,u,v⟩ := b
    simp only [restTags, pairTags, List.map_append, List.map_cons, List.map_nil]
    change (u :: v :: ends (bs.map Prod.snd)).Sublist (g.tags.map Prod.fst ++ (u :: v :: (restTags last bs).map Prod.fst))
    exact (ih.cons_cons v |>.cons_cons u).trans (List.sublist_append_right _ _)
theorem Layout.mates_nodup (L : Layout V) (hn : (L.tags.map Prod.fst).Nodup) : (ends L.mates).Nodup := by
  cases L with
  | isolated _ _ => exact List.nodup_nil
  | paired p bs last =>
    apply (mates_perm p.2 p.1 bs).nodup_iff.mpr
    exact hn.sublist ((pairEnds_sublist last bs).cons_cons p.2 |>.cons_cons p.1)
theorem Layout.mate_mem (L : Layout V) {x : V} (hx : x ∈ ends L.mates) : x ∈ L.tags.map Prod.fst := by
  cases L with
  | isolated _ _ => simp [Layout.mates, ends] at hx
  | paired p bs last =>
    exact ((pairEnds_sublist last bs).cons_cons p.2 |>.cons_cons p.1).subset ((mates_perm p.2 p.1 bs).mem_iff.mp hx)
private theorem pair_subword_rest {q : PairV V} (bs : List (Block V)) (last : VertexGap V)
    (hq : q ∈ bs.map Prod.snd) : ∃ a b, restTags last bs = a ++ pairTags q ++ b := by
  induction bs with
  | nil => simp at hq
  | cons head bs ih =>
    rcases head with ⟨g,p⟩
    rcases List.mem_cons.mp hq with rfl | h
    · exact ⟨g.tags, restTags last bs, by simp [restTags,List.append_assoc]⟩
    · obtain ⟨a,b,he⟩ := ih h
      exact ⟨g.tags ++ pairTags p ++ a,b,by simp [restTags,he,List.append_assoc]⟩
theorem Layout.pair_subword {q : PairV V} (L : Layout V) (hq : q ∈ L.pairs) :
    ∃ a b, L.tags = a ++ pairTags q ++ b := by
  cases L with
  | isolated _ _ => simp [Layout.pairs] at hq
  | paired p bs last =>
    rcases List.mem_cons.mp hq with rfl | h
    · exact ⟨[],restTags last bs,rfl⟩
    · obtain ⟨a,b,he⟩ := pair_subword_rest bs last h
      exact ⟨pairTags p ++ a,b,by simp [Layout.tags,he,List.append_assoc]⟩
def allows (c : V → Path.Color) (g : VertexGap V) (x y : V) : Prop :=
  c x ≠ c y ∨ (g.colors c).resets (c x)
theorem allows_of_inner_color (c : V → Path.Color) (g : VertexGap V) (x y z : V)
    (hz : (z,true) ∈ g.tags) (hc : c z = c x) : allows c g x y := by
  apply Or.inr
  induction g with
  | one => simp [VertexGap.tags] at hz
  | extra => trivial
  | mark u v s ih =>
    change c x = c v ∨ (s.colors c).resets (c x)
    rcases (by simpa [VertexGap.tags] using hz : z = v ∨ (z,true) ∈ s.tags) with rfl | hm
    · exact .inl hc.symm
    · exact .inr (ih hm)
def VertexGap.hasDouble : VertexGap V → Prop
  | .one _ => False
  | .extra _ _ => True
  | .mark _ _ rest => rest.hasDouble
private def doubleIn (xs : List (V × Bool)) : Prop :=
  ∃ a u v b, xs = a ++ (u,false) :: (v,false) :: b
private theorem doubleIn_cons {z : V × Bool} {xs : List (V × Bool)} :
    doubleIn (z :: xs) ↔ (z.2 = false ∧ ∃ v b, xs = (v,false) :: b) ∨ doubleIn xs := by
  constructor
  · rintro ⟨a,u,v,b,h⟩
    cases a with
    | nil =>
      obtain ⟨hz,hx⟩ := List.cons.inj h
      exact .inl ⟨hz ▸ rfl,v,b,hx⟩
    | cons w a =>
      exact .inr ⟨a,u,v,b,(List.cons.inj h).2⟩
  · rintro (⟨hz,v,b,rfl⟩ | ⟨a,u,v,b,rfl⟩)
    · exact ⟨[], z.1, v, b, by cases z; simp_all⟩
    · exact ⟨z::a,u,v,b,rfl⟩
theorem VertexGap.hasDouble_of_subword (g : VertexGap V) (a : List (V × Bool)) (u v : V)
    (b : List (V × Bool)) (sub : g.tags = a ++ (u,false) :: (v,false) :: b) : g.hasDouble := by
  have h : doubleIn g.tags := ⟨a,u,v,b,sub⟩
  clear sub
  induction g with
  | one w =>
    obtain ⟨p,u,v,s,h⟩ := h
    have hl := congrArg List.length h
    simp [tags] at hl
    omega
  | extra => trivial
  | mark x y g ih =>
    change doubleIn ((x,false) :: (y,true) :: g.tags) at h
    rcases doubleIn_cons.mp h with ⟨_,u,b,hu⟩ | h
    · simp at hu
    · exact ih ((doubleIn_cons.mp h).resolve_left (by simp))
theorem allows_of_double (c : V → Path.Color) (g : VertexGap V) (x y : V)
    (hd : g.hasDouble) : allows c g x y := by
  apply Or.inr
  induction g with
  | one => exact hd.elim
  | extra => trivial
  | mark u v g ih => exact Or.inr (ih hd)
def accepts (c : V → Path.Color) (closing left : V) (last : VertexGap V) : List (Block V) → Prop
  | [] => allows c last left closing
  | (g,p) :: bs => allows c g left p.2 ∧ accepts c closing p.1 last bs
def Layout.accepts (L : Layout V) (c : V → Path.Color) : Prop :=
  match L with
  | .isolated _ _ => True
  | .paired p bs last => Four.accepts c p.2 p.1 last bs
private theorem chain_extension (c : V → Path.Color) (r l : V) (bs : List (Block V)) (last : VertexGap V)
    (internal : ∀ p ∈ bs.map Prod.snd, c p.1 ≠ c p.2)
    (accepted : accepts c r l last bs) :
    Path.Extension (c l) ((restTags last bs).map (paint c)) (c r) := by
  induction bs generalizing l with
  | nil =>
    rw [restTags, VertexGap.paint_tags]
    exact (Path.gap_iff _ _ _).mpr accepted
  | cons h bs ih =>
    rcases h with ⟨g,u,v⟩
    have uv : c u ≠ c v := internal (u,v) (by simp)
    rw [restTags, List.map_append, List.map_append, VertexGap.paint_tags]
    apply Path.append ((Path.gap_iff _ _ _).mpr accepted.1)
    apply Path.append (Path.pair_extension ⟨c u, c v, uv⟩)
    exact ih u (fun p hp => internal p (by simp [hp])) accepted.2
theorem Layout.extension_of_accepts (L : Layout V) (c : V → Path.Color)
    (pairs : ∀ p ∈ L.pairs, c p.1 ≠ c p.2) (accepted : L.accepts c) :
    ∃ a, Path.Extension a (L.tags.map (paint c)) a := by
  cases L with
  | isolated v s =>
    change ∃ a, Path.Extension a (paint c v :: s.tags.map (paint c)) a
    rw [VertexGap.paint_tags]
    exact Path.cycle_isolated _ _
  | paired p bs last =>
    have uv := pairs p (by simp [Layout.pairs])
    refine ⟨c p.2, ?_⟩
    change Path.Extension _ ((pairTags p ++ restTags last bs).map _) _
    rw [List.map_append]
    exact Path.append (Path.pair_extension ⟨_, _, uv⟩) (chain_extension c _ _ _ _
      (fun q hq => pairs q (by simp [Layout.pairs,hq])) accepted)
private theorem accepts_of_mates (c : V → Path.Color) (r l : V) (last : VertexGap V) (bs : List (Block V))
    (mates : ∀ p ∈ mateList r l bs, c p.1 ≠ c p.2) : accepts c r l last bs := by
  induction bs generalizing l with
  | nil => exact Or.inl (mates (l,r) (by simp [mateList]))
  | cons h bs ih =>
    obtain ⟨g,u,v⟩ := h
    exact ⟨Or.inl (mates (l,v) (by simp [mateList])), ih u (fun q hq => mates q (by simp [mateList,hq]))⟩
theorem Layout.extension (L : Layout V) (c : V → Path.Color)
    (pairs : ∀ p ∈ L.pairs, c p.1 ≠ c p.2)
    (mates : ∀ p ∈ L.mates, c p.1 ≠ c p.2) :
    ∃ a, Path.Extension a (L.tags.map (paint c)) a := by
  apply L.extension_of_accepts c pairs
  cases L with
  | isolated => trivial
  | paired p bs last => exact accepts_of_mates c _ _ last bs mates
end Kostochka.Four
end
section -- DegreeFourCycles
namespace Kostochka.Four
open SimpleGraph
variable {V : Type} {F : SimpleGraph V}
structure Atlas (F : SimpleGraph V) where
  size : F.ConnectedComponent → ℕ
  three : ∀ j, 3 ≤ size j
  vertices : (Σ j, Fin (size j)) ≃ V
  adj : ∀ j i, F.Adj (vertices ⟨j,i⟩) (vertices ⟨j,finRotate (size j) i⟩)
theorem rotate_val {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply]
  change (i.val + 1 % n) % n = _
  rw [Nat.mod_eq_of_lt (show 1 < n by omega)]
private theorem coords [Fintype V] [DecidableRel F.Adj] (reg : ∀ v, F.degree v = 2)
    (j : F.ConnectedComponent) : ∃ n : ℕ, 3 ≤ n ∧
      ∃ f : Fin n ≃ {x // F.connectedComponentMk x = j}, ∀ i, F.Adj (f i).val (f (finRotate n i)).val := by
  classical
  have cyc : F.IsCycles := by
    intro v hv
    rw [← reg v, ← F.card_neighborSet_eq_degree]
    exact Nat.card_eq_fintype_card
  obtain ⟨v, hv⟩ := j.nonempty_supp
  have hn : (F.neighborSet v).Nonempty := (F.degree_pos_iff_exists_adj _).mp (by simp [reg])
  obtain ⟨p, hp, hc⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv hn
  have three := hp.three_le_length
  let fv : Fin p.length → {x // F.connectedComponentMk x = j} := fun i =>
    ⟨p.getVert i.val, (j.mem_supp_iff _).mp (hc ▸ (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support _)))⟩
  have bi : Function.Bijective fv := by
    constructor
    · intro x y h
      apply Fin.ext
      exact hp.getVert_injOn' (show x.val ≤ p.length-1 by omega)
        (show y.val ≤ p.length-1 by omega) (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩
      have mem : x ∈ p.support := p.mem_verts_toSubgraph.mp (hc ▸ (j.mem_supp_iff _).mpr hx)
      obtain ⟨i, hi, hle⟩ := Walk.mem_support_iff_exists_getVert.mp mem
      by_cases hlast : i = p.length
      · subst i
        have he : v = x := by simpa using hi
        refine ⟨⟨0, by omega⟩, Subtype.ext ?_⟩
        exact (p.getVert_zero).trans he
      · exact ⟨⟨i, by omega⟩, Subtype.ext hi⟩
  refine ⟨p.length, three, Equiv.ofBijective fv bi, fun i => ?_⟩
  change F.Adj (p.getVert i.val) (p.getVert (finRotate p.length i).val)
  rw [rotate_val three]
  have ha := p.adj_getVert_succ i.isLt
  by_cases he : i.val + 1 = p.length
  · simpa [he] using ha
  · rwa [Nat.mod_eq_of_lt (by omega)]
noncomputable def atlasOfRegular [Fintype V] [DecidableRel F.Adj] (reg : ∀ v, F.degree v = 2) :
    Atlas F := by
  classical
  choose n hn e ha using coords reg
  refine ⟨n, hn, (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv F.connectedComponentMk), ?_⟩
  exact ha
noncomputable def Atlas.next (A : Atlas F) : Equiv.Perm V :=
  A.vertices.symm.trans ((Equiv.sigmaCongrRight (fun j => finRotate (A.size j))).trans A.vertices)
theorem Atlas.next_coordinate (A : Atlas F) (j) (i : Fin (A.size j)) :
    A.next (A.vertices ⟨j,i⟩) = A.vertices ⟨j,finRotate _ i⟩ := by simp [Atlas.next]
theorem Atlas.adj_next (A : Atlas F) (v : V) : F.Adj v (A.next v) := by
  obtain ⟨⟨j,i⟩,rfl⟩ := A.vertices.surjective v
  rw [A.next_coordinate]
  exact A.adj j i
theorem Atlas.no_two_cycle (A : Atlas F) (v : V) : A.next (A.next v) ≠ v := by
  obtain ⟨⟨j,i⟩,rfl⟩ := A.vertices.surjective v
  rw [A.next_coordinate, A.next_coordinate]
  intro eq
  have h : finRotate (A.size j) (finRotate (A.size j) i) = i := by
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using A.vertices.injective eq
  have he := congrArg Fin.val h
  have hn := A.three j
  simp only [rotate_val hn] at he
  by_cases last : i.val+1=A.size j
  · simp [last, Nat.mod_eq_of_lt (show 1 < A.size j by omega)] at he
    omega
  · rw [Nat.mod_eq_of_lt (show i.val+1 < A.size j by omega)] at he
    by_cases penult : i.val+1+1=A.size j
    · rw [penult, Nat.mod_self] at he; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at he; omega
noncomputable def Atlas.outgoing (A : Atlas F) (v : V) : F.edgeSet :=
  ⟨s(v, A.next v), A.adj_next v⟩
private theorem Atlas.neighbor_cases (A : Atlas F) (hc : F.IsCycles) {v w : V} (h : F.Adj v w) :
    w = A.next v ∨ A.next w = v := by
  by_cases hf : w = A.next v
  · exact .inl hf
  right
  have hprev : F.Adj v (A.next.symm v) := by simpa using (A.adj_next (A.next.symm v)).symm
  have hne : A.next v ≠ A.next.symm v := by
    intro e; exact A.no_two_cycle v ((congrArg A.next e).trans (A.next.apply_symm_apply v))
  obtain ⟨z, _, unique⟩ := hc.existsUnique_ne_adj (A.adj_next v)
  have hw := unique w ⟨Ne.symm hf, h⟩
  have hy := unique (A.next.symm v) ⟨hne, hprev⟩
  exact (congrArg A.next (hw.trans hy.symm)).trans (A.next.apply_symm_apply v)
noncomputable def Atlas.edgeEquiv (A : Atlas F) (hc : F.IsCycles) : V ≃ F.edgeSet := by
  apply Equiv.ofBijective A.outgoing
  constructor
  · intro x y h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨he, _⟩ | ⟨he, hf⟩
    · exact he
    · exact (A.no_two_cycle y ((congrArg A.next he.symm).trans hf)).elim
  · rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rcases A.neighbor_cases hc he with h | h
      · exact ⟨x, Subtype.ext (Sym2.eq_iff.mpr (.inl ⟨rfl, h.symm⟩))⟩
      · exact ⟨y, Subtype.ext (Sym2.eq_iff.mpr (.inr ⟨rfl, h⟩))⟩
theorem Atlas.edgeColors (A : Atlas F) (hc : F.IsCycles) (label : V → Option (Fin 3))
    (f : V → Fin 3) (hf : ∀ v, f v ≠ f (A.next v) ∧ label v ≠ some (f v) ∧
      label v ≠ some (f (A.next v))) :
    ∃ color : F.edgeSet → Fin 3,
      (∀ e e', e ≠ e' → (∃ v, v ∈ e.val ∧ v ∈ e'.val) → color e ≠ color e') ∧
      ∀ v e, v ∈ e.val → label v ≠ some (color e) := by
  let E := A.edgeEquiv hc
  let color (e : F.edgeSet) := f (A.next (E.symm e))
  have edge (u : V) : (E u).val = s(u, A.next u) := rfl
  have co (u : V) : color (E u) = f (A.next u) := by simp [color]
  refine ⟨color, ?_, ?_⟩
  · intro e e' hne ⟨v,hv,hv'⟩
    obtain ⟨u,rfl⟩ := E.surjective e
    obtain ⟨w,rfl⟩ := E.surjective e'
    rw [co, co]
    rw [edge, Sym2.mem_iff] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with he | he
    · exact (hne (congrArg E he)).elim
    · rw [← he]; exact (hf _).1.symm
    · rw [← he]; exact (hf _).1
    · exact (hne (congrArg E (A.next.injective he))).elim
  · intro v e hv
    obtain ⟨u,rfl⟩ := E.surjective e
    rw [co, edge, Sym2.mem_iff] at *
    rcases hv with rfl | rfl
    · exact (hf _).2.2
    · exact (hf _).2.1
end Kostochka.Four
end
section -- DegreeFourMatching
namespace Kostochka.Cut
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V]
theorem color_of_rank (H : SimpleGraph V) [DecidableRel H.Adj] (rank : V → ℕ)
    (k : ℕ) (hr : ∀ v, ((H.neighborFinset v).filter fun w => rank w ≤ rank v).card < k)
    (hk : 0 < k) : ∃ c : V → Fin k, ∀ u v, H.Adj u v → c u ≠ c v := by
  classical
  suffices build : ∀ s : Finset V, ∃ c : V → Fin k,
      ∀ u ∈ s, ∀ v ∈ s, H.Adj u v → c u ≠ c v by
    obtain ⟨c, hc⟩ := build univ
    exact ⟨c, fun u v => hc u (mem_univ u) v (mem_univ v)⟩
  intro s
  induction s using Finset.strongInductionOn
  rename_i s ih
  ·
    by_cases hs : s.Nonempty
    · obtain ⟨u, hu, hmax⟩ := s.exists_max_image rank hs
      obtain ⟨c, hc⟩ := ih (s.erase u) (Finset.erase_ssubset hu)
      let earlier := (H.neighborFinset u).filter fun w => rank w ≤ rank u
      have lt : (earlier.image c).card < (univ : Finset (Fin k)).card := by
        simpa using (Finset.card_image_le (f := c) (s := earlier)).trans_lt (hr u)
      obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card lt
      let d (v : V) := if v = u then a else c v
      have avoid (v : V) (hv : v ∈ s) (hadj : H.Adj u v) : a ≠ c v := by
        intro eq
        exact ha (eq ▸ mem_image_of_mem c (mem_filter.mpr
          ⟨(H.mem_neighborFinset _ _).mpr hadj, hmax v hv⟩ : v ∈ earlier))
      refine ⟨d, fun x hx y hy hxy => ?_⟩
      by_cases hxu : x = u
      · subst x
        simpa [d, hxy.ne.symm] using avoid y hy hxy
      · by_cases hyu : y = u
        · subst y; simpa [d, hxu] using (avoid x hx hxy.symm).symm
        · simpa [d, hxu, hyu] using hc x (mem_erase.mpr ⟨hxu, hx⟩) y (mem_erase.mpr ⟨hyu, hy⟩) hxy
    · exact ⟨fun _ => ⟨0, hk⟩, by simp [Finset.not_nonempty_iff_eq_empty.mp hs]⟩
theorem forest_add_matching (G extra H : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel extra.Adj] [DecidableRel H.Adj] (p : V → Bool)
    (hforest : ForestCut G p) (hmatch : ∀ u, extra.degree u ≤ 1)
    (cover : ∀ u v, H.Adj u v → (G.Adj u v ∧ p u = p v) ∨ extra.Adj u v) :
    ∃ c : V → Fin 3, ∀ u v, H.Adj u v → c u ≠ c v := by
  obtain ⟨rank, hr⟩ := hforest
  apply color_of_rank H rank 3 _ (by decide)
  intro u
  let tree := (G.neighborFinset u).filter (fun w => p w = p u ∧ rank w ≤ rank u)
  have sub : ((H.neighborFinset u).filter (fun w => rank w ≤ rank u)) ⊆ tree ∪ extra.neighborFinset u := by
    intro v hv
    obtain ⟨hadj, hle⟩ := Finset.mem_filter.mp hv
    rcases cover _ _ ((H.mem_neighborFinset _ _).mp hadj) with ⟨h, col⟩ | h
    · exact mem_union_left _ (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, col.symm, hle⟩)
    · exact mem_union_right _ ((extra.mem_neighborFinset _ _).mpr h)
  have card := (card_le_card sub).trans (card_union_le _ _)
  have ht : tree.card ≤ 1 := hr u
  rw [extra.card_neighborFinset_eq_degree] at card
  have hm := hmatch u
  omega
end Kostochka.Cut
end
section -- DegreeFourMates
namespace Kostochka.Four
open SimpleGraph Finset
variable {V : Type}
def Joins (ps : List (PairV V)) (x y : V) : Prop := (x,y) ∈ ps ∨ (y,x) ∈ ps
private theorem joins_mem {ps : List (PairV V)} {x y : V} (h : Joins ps x y) : x ∈ ends ps := by
  rcases h with h | h
  · exact List.mem_flatMap.mpr ⟨(x,y),h,by simp⟩
  · exact List.mem_flatMap.mpr ⟨(y,x),h,by simp⟩
private theorem joins_cons {p : PairV V} {ps} {x y : V} :
    Joins (p :: ps) x y ↔ (p = (x,y) ∨ p = (y,x)) ∨ Joins ps x y := by
  simp only [Joins, List.mem_cons]; tauto
theorem joins_irrefl {ps : List (PairV V)} (h : (ends ps).Nodup) (u : V) : ¬Joins ps u u := by
  induction ps with
  | nil => simp [Joins]
  | cons p ps ih =>
    rcases p with ⟨x,y⟩
    change (x :: y :: ends ps).Nodup at h
    obtain ⟨hx, hy, ht⟩ := List.nodup_cons.mp h |>.imp_right List.nodup_cons.mp
    intro he
    rcases joins_cons.mp he with (hp|hp) | ht'
    · cases hp; exact hx (by simp)
    · cases hp; exact hx (by simp)
    · exact ih ht ht'
theorem joins_unique {ps : List (PairV V)} (h : (ends ps).Nodup) {u x y : V}
    (hx : Joins ps u x) (hy : Joins ps u y) : x = y := by
  induction ps with
  | nil => simp [Joins] at hx
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    change (a :: b :: ends ps).Nodup at h
    have ha : a ∉ ends ps := fun h' => (List.nodup_cons.mp h).1 (List.mem_cons_of_mem _ h')
    have hb := (List.nodup_cons.mp (List.nodup_cons.mp h).2).1
    have ht := (List.nodup_cons.mp (List.nodup_cons.mp h).2).2
    rcases joins_cons.mp hx with (hx|hx) | hx <;> rcases joins_cons.mp hy with (hy|hy) | hy
    all_goals first | exact ih ht hx hy | cases hx <;> cases hy <;> rfl |
      (have huv := joins_mem hy; cases hx; grind) | (have huv := joins_mem hx; cases hy; grind)
variable {J : Type} (L : J → Layout V)
def mateGraph (nodup : ∀ j, ((L j).tags.map Prod.fst).Nodup) : SimpleGraph V where
  Adj x y := ∃ j, Joins (L j).mates x y
  symm.symm _ _ := fun ⟨j,h⟩ => ⟨j,Or.symm h⟩
  loopless.irrefl x := fun ⟨j,h⟩ => joins_irrefl ((L j).mates_nodup (nodup j)) x h
theorem mateGraph_degree [Fintype V] [DecidableEq V]
    (nodup : ∀ j, ((L j).tags.map Prod.fst).Nodup)
    (separate : ∀ {j k : J} {u : V}, u ∈ (L j).tags.map Prod.fst → u ∈ (L k).tags.map Prod.fst → j = k)
    [DecidableRel (mateGraph L nodup).Adj] (u : V) : (mateGraph L nodup).degree u ≤ 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_one.mpr (fun x hx y hy => ?_)
  obtain ⟨j,hx⟩ := ((mateGraph L nodup).mem_neighborFinset _ _).mp hx
  obtain ⟨k,hy⟩ := ((mateGraph L nodup).mem_neighborFinset _ _).mp hy
  have eq := separate ((L j).mate_mem (joins_mem hx)) ((L k).mate_mem (joins_mem hy))
  subst k
  exact joins_unique ((L j).mates_nodup (nodup j)) hx hy
theorem map_isRotated {α β : Type} (f : α → β) {xs ys : List α} (h : xs.IsRotated ys) :
    (xs.map f).IsRotated (ys.map f) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k,by simp⟩
variable {F : SimpleGraph V}
def Atlas.word (A : Atlas F) (side : V → Bool) (b : Bool) (j : F.ConnectedComponent) : List (V × Bool) :=
  List.ofFn fun i => let v := A.vertices ⟨j,i⟩; (v, decide (side v = b))
theorem Atlas.word_nodup (A : Atlas F) (p : V → Bool) (b j) : ((A.word p b j).map Prod.fst).Nodup := by
  simp only [Atlas.word, List.map_ofFn, Function.comp_def]
  apply List.nodup_ofFn_ofInjective
  intro x y h
  exact eq_of_heq ((Sigma.mk.inj_iff.mp (A.vertices.injective h)).2)
theorem Atlas.word_separate (A : Atlas F) (p : V → Bool) (b) {j k : F.ConnectedComponent} {u : V}
    (hj : u ∈ (A.word p b j).map Prod.fst) (hk : u ∈ (A.word p b k).map Prod.fst) : j = k := by
  simp only [Atlas.word, List.map_ofFn, Function.comp_def, List.mem_ofFn] at hj hk
  obtain ⟨i,hi⟩ := hj
  obtain ⟨l,hl⟩ := hk
  exact congrArg Sigma.fst (A.vertices.injective (hi.trans hl.symm))
end Kostochka.Four
end
section -- DegreeFour
namespace Kostochka.Four
open SimpleGraph
variable {V : Type} (G : SimpleGraph V)
structure Palette (side : V → Bool) (factor : G.edgeSet → Bool) (b : Bool) where
  vertices : V → Fin 3
  edges : G.edgeSet → Fin 3
  properVertices : ∀ u v, side u = b → side v = b → G.Adj u v → vertices u ≠ vertices v
  properEdges : ∀ e f, factor e = b → factor f = b → e ≠ f →
    (∃ x, x ∈ e.val ∧ x ∈ f.val) → edges e ≠ edges f
  properIncidence : ∀ u e, side u = b → factor e = b → u ∈ e.val → vertices u ≠ edges e
private def place (b : Bool) (i : Fin 3) : Fin 6 :=
  if b then ⟨3 + i.val, by omega⟩ else ⟨i.val, by omega⟩
private theorem place_eq {a b : Bool} {i j : Fin 3} (h : place a i = place b j) :
    a = b ∧ i = j := by
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp_all [place, Fin.ext_iff] <;> omega
theorem six_of_palettes (side : V → Bool) (factor : G.edgeSet → Bool)
    (p : ∀ b, Palette G side factor b) : G.totalChromaticNumber ≤ 6 := by
  apply Nat.sInf_le
  let v (x : V) := place (side x) ((p (side x)).vertices x)
  let e (x : G.edgeSet) := place (factor x) ((p (factor x)).edges x)
  refine ⟨Sum.elim v e, ?_, ?_, ?_⟩
  · intro x y hadj h
    obtain ⟨hs, eq⟩ := place_eq (show v x = v y from h)
    change side x = side y at hs
    exact (p (side y)).properVertices x y hs rfl hadj ((congrArg (fun b => (p b).vertices x) hs).symm.trans eq)
  · intro x y hne hmeet h
    obtain ⟨hs, eq⟩ := place_eq (show e x = e y from h)
    change factor x = factor y at hs
    exact (p (factor y)).properEdges x y hs rfl hne hmeet ((congrArg (fun b => (p b).edges x) hs).symm.trans eq)
  · intro x y hmem h
    obtain ⟨hs, eq⟩ := place_eq (show v x = e y from h)
    change side x = factor y at hs
    exact (p (factor y)).properIncidence x y hs rfl hmem ((congrArg (fun b => (p b).vertices x) hs).symm.trans eq)
end Kostochka.Four
end
section -- DegreeFourPalette
namespace Kostochka.Four
open SimpleGraph
variable {V : Type} {F : SimpleGraph V}
private theorem Atlas.rotated_adj (A : Atlas F) (p : V → Bool) (b j k t)
    (ht : t+1 < ((A.word p b j).rotate k).length) :
    F.Adj (((A.word p b j).rotate k)[t]'(by omega)).1 (((A.word p b j).rotate k)[t+1]).1 := by
  simp only [List.getElem_rotate, Atlas.word, List.length_ofFn, List.getElem_ofFn]
  let i : Fin (A.size j) := ⟨(t+k) % A.size j, Nat.mod_lt _ (by have := A.three j; omega)⟩
  have e : (finRotate (A.size j) i).val = (t+1+k) % A.size j := by
    rw [rotate_val (A.three j)]
    simp only [i, Nat.mod_add_mod]
    congr 1
    omega
  have hidx : finRotate (A.size j) i = ⟨(t+1+k) % A.size j, Nat.mod_lt _ (by have := A.three j; omega)⟩ := Fin.ext e
  exact hidx ▸ A.adj j i
private theorem Atlas.marked (A : Atlas F) (p : V → Bool) (b j) {x : V}
    (h : (x,true) ∈ A.word p b j) : p x = b := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
  change (_, decide (p (A.vertices ⟨j,i⟩) = b)) = (x,true) at hi
  obtain ⟨hv,hb⟩ := Prod.mk.inj hi
  simpa [← hv] using hb
theorem Atlas.original_pair (A : Atlas F) (side : V → Bool) (b j)
    (L : Layout V) (hr : (A.word side b j).IsRotated L.tags) {q : PairV V} (hq : q ∈ L.pairs) :
    F.Adj q.1 q.2 ∧ side q.1 = b ∧ side q.2 = b := by
  obtain ⟨a,d,sub⟩ := L.pair_subword hq
  have m₁ : (q.1,true) ∈ L.tags := by simp [sub,pairTags]
  have m₂ : (q.2,true) ∈ L.tags := by simp [sub,pairTags]
  refine ⟨?_, A.marked side b j (hr.mem_iff.mpr m₁), A.marked side b j (hr.mem_iff.mpr m₂)⟩
  obtain ⟨k,hk⟩ := hr
  have he : (A.word side b j).rotate k = a ++ (q.1,true) :: (q.2,true) :: d := by
    simp [hk,sub,pairTags,List.append_assoc]
  have hadj := A.rotated_adj side b j k a.length (by simp [he])
  have extract (w : List (V × Bool)) (heq : w = a ++ (q.1,true) :: (q.2,true) :: d)
      (h : a.length+1 < w.length)
      (ad : F.Adj (w[a.length]'(by omega)).1 (w[a.length+1]).1) : F.Adj q.1 q.2 := by
    subst w
    have hone : a.length.succ - a.length = 1 := by omega
    simpa only [List.getElem_append_right (Nat.le_refl _), List.getElem_append_right (Nat.le_succ _),
      Nat.sub_self, hone, Nat.add_sub_cancel_left, List.getElem_cons_zero, List.getElem_cons_succ] using ad
  exact extract _ he (by simp [he]) hadj
private theorem coords_colors {n : ℕ} (hn : 3 ≤ n) (c : Fin n → Option Path.Color)
    {a} (h : Path.Extension a (List.ofFn c) a) :
    ∃ f : Fin n → Path.Color, ∀ i, f i ≠ f (finRotate n i) ∧
      c i ≠ some (f i) ∧ c i ≠ some (f (finRotate n i)) := by
  obtain ⟨f,h0,hl,hf⟩ := h.edgeColors
  simp only [List.length_ofFn] at hl
  refine ⟨fun i => f i.val, fun i => ?_⟩
  have he : f (finRotate n i).val = f (i.val+1) := by
    rw [rotate_val hn]
    by_cases hlast : i.val+1 = n
    · simp [hlast,h0,hl]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have value : (List.ofFn c)[i.val]'(by simp) = c i := List.getElem_ofFn _
  simpa only [he,value] using hf i.val (by simp)
theorem Atlas.avoiding_of_extensions (A : Atlas F) (hc : F.IsCycles) (label : V → Option Path.Color)
    (extending : ∀ j, ∃ a, Path.Extension a (List.ofFn (fun i => label (A.vertices ⟨j,i⟩))) a) :
    ∃ ec : F.edgeSet → Fin 3,
      (∀ e e', e ≠ e' → (∃ v, v ∈ e.val ∧ v ∈ e'.val) → ec e ≠ ec e') ∧
      ∀ v e, v ∈ e.val → label v ≠ some (ec e) := by
  have colors j := (extending j).elim fun _ ha => coords_colors (A.three j) _ ha
  choose f hf using colors
  let vcolor (v : V) := let t := A.vertices.symm v; f t.1 t.2
  have hv (v : V) : vcolor v ≠ vcolor (A.next v) ∧ label v ≠ some (vcolor v) ∧
      label v ≠ some (vcolor (A.next v)) := by
    obtain ⟨⟨j,i⟩,rfl⟩ := A.vertices.surjective v
    have eval (j) (i : Fin (A.size j)) : vcolor (A.vertices ⟨j,i⟩) = f j i := by
      unfold vcolor
      rw [Equiv.symm_apply_apply]
    simpa only [Atlas.next_coordinate, eval] using hf j i
  exact A.edgeColors hc label vcolor hv
structure FactorPalette (G F : SimpleGraph V) (side : V → Bool) (b : Bool) where
  vertices : V → Fin 3
  edges : F.edgeSet → Fin 3
  properVertices : ∀ u v, side u = b → side v = b → G.Adj u v → vertices u ≠ vertices v
  properEdges : ∀ e f, e ≠ f → (∃ x, x ∈ e.val ∧ x ∈ f.val) → edges e ≠ edges f
  properIncidence : ∀ u e, side u = b → u ∈ e.val → vertices u ≠ edges e
private def sameSide (G : SimpleGraph V) (side : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ side u = side v
  symm.symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl _ h := h.1.ne rfl
theorem factorPalette_of_layouts [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool) (b : Bool)
    (forest : Cut.ForestCut G side) (sub : F ≤ G) (hc : F.IsCycles)
    (A : Atlas F) (L : F.ConnectedComponent → Layout V)
    (hr : ∀ j, (A.word side b j).IsRotated (L j).tags) : Nonempty (FactorPalette G F side b) := by
  classical
  have hd j := (map_isRotated Prod.fst (hr j)).nodup_iff.mp (A.word_nodup side b j)
  let M := mateGraph L hd
  have dm u : M.degree u ≤ 1 := by
    apply mateGraph_degree
    intro j k v hj hk
    exact A.word_separate side b ((map_isRotated Prod.fst (hr j)).mem_iff.mpr hj)
      ((map_isRotated Prod.fst (hr k)).mem_iff.mpr hk)
  let H := sameSide G side ⊔ M
  obtain ⟨vc,hvc⟩ := Cut.forest_add_matching G M H side forest dm (fun _ _ h => h)
  let label (v : V) : Option Path.Color := if side v = b then some (vc v) else none
  have ext j : ∃ a, Path.Extension a (List.ofFn (fun i => label (A.vertices ⟨j,i⟩))) a := by
    obtain ⟨a,ha⟩ := (L j).extension vc (fun q hq => by
      obtain ⟨h₁,h₂,h₃⟩ := A.original_pair side b j _ (hr j) hq
      exact hvc _ _ (.inl ⟨sub h₁,h₂.trans h₃.symm⟩)) (fun q hq =>
        hvc _ _ (.inr ⟨j,.inl hq⟩))
    simpa [Atlas.word, List.map_ofFn, Function.comp_def, paint, label] using
      ha.rotate (map_isRotated (paint vc) (hr j).symm)
  obtain ⟨ec,he,hve⟩ := A.avoiding_of_extensions hc label ext
  refine ⟨⟨vc,ec,fun u v hu hv hadj => hvc _ _ (.inl ⟨hadj,hu.trans hv.symm⟩),he,?_⟩⟩
  intro u e hu hmem
  simpa [label, hu] using hve u e hmem
private noncomputable def FactorPalette.lift {G F : SimpleGraph V} {side : V → Bool} {b : Bool}
    (P : FactorPalette G F side b) (factor : G.edgeSet → Bool)
    (contained : ∀ e, factor e = b → e.val ∈ F.edgeSet) : Palette G side factor b := by
  classical
  let edges (e : G.edgeSet) := if h : e.val ∈ F.edgeSet then P.edges ⟨e.val,h⟩ else 0
  refine ⟨P.vertices,edges,P.properVertices,?_,?_⟩
  · intro e f he hf hne hmeet
    have he' := contained e he
    have hf' := contained f hf
    simp only [edges, dif_pos he', dif_pos hf']
    apply P.properEdges _ _ _ hmeet
    exact fun eq => hne (Subtype.ext (congrArg (fun t : F.edgeSet => t.val) eq))
  · intro u e hu he hm
    have he' := contained e he
    simpa only [edges,dif_pos he'] using P.properIncidence u ⟨e.val,he'⟩ hu hm
theorem six_of_factorPalettes (G F₁ F₂ : SimpleGraph V) (side : V → Bool)
    (union : F₁ ⊔ F₂ = G)
    (P : FactorPalette G F₁ side false) (Q : FactorPalette G F₂ side true) :
    G.totalChromaticNumber ≤ 6 := by
  classical
  let factor (e : G.edgeSet) := decide (e.val ∈ F₂.edgeSet)
  apply six_of_palettes G side factor
  intro b
  cases b with
  | false =>
    apply P.lift factor
    intro e he
    have hu : e.val ∈ (F₁ ⊔ F₂).edgeSet := union ▸ e.property
    rw [edgeSet_sup] at hu
    exact hu.resolve_right (by simpa [factor] using he)
  | true =>
    apply Q.lift factor
    intro e he
    simpa [factor] using he
end Kostochka.Four
end
section -- DegreeFourFactors
namespace Kostochka.Four
open SimpleGraph
variable {V : Type}
def NoMarkedTriple {n : ℕ} (f : Fin n → V × Bool) :=
  ∀ i, ¬ ((f i).2 = true ∧ (f (finRotate n i)).2 = true ∧
    (f (finRotate n (finRotate n i))).2 = true)
private theorem Atlas.noMarkedTriple {F : SimpleGraph V} (A : Atlas F) (side : V → Bool) (b j)
    (split : ∀ u v w, v ≠ w → side u = side v → side u = side w → ¬(F.Adj u v ∧ F.Adj u w)) :
    NoMarkedTriple (fun i : Fin (A.size j) =>
      let v := A.vertices ⟨j,i⟩; (v,decide (side v = b))) := by
  intro i h
  simp only [decide_eq_true_eq] at h
  let x := A.vertices ⟨j,i⟩
  let y := A.next x
  let z := A.next y
  have labels : side x = b ∧ side y = b ∧ side z = b := by
    simpa only [x,y,z,Atlas.next_coordinate] using h
  exact split y x z (A.no_two_cycle x).symm (labels.2.1.trans labels.1.symm)
    (labels.2.1.trans labels.2.2.symm) ⟨(A.adj_next x).symm, A.adj_next y⟩
theorem six_of_ordered_factors_with_parser [Fintype V] [DecidableEq V]
    (parse : ∀ (n : ℕ) (f : Fin n → V × Bool), 3 ≤ n → NoMarkedTriple f →
      ∃ L : Layout V, (List.ofFn f).IsRotated L.tags)
    (G F₁ F₂ : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    (side : V → Bool) (forest : Cut.ForestCut G side) (union : F₁ ⊔ F₂ = G)
    (reg₁ : ∀ v, F₁.degree v = 2) (reg₂ : ∀ v, F₂.degree v = 2)
    (split : ∀ u v w, v ≠ w → side u = side v → side u = side w →
      ¬ (F₁.Adj u v ∧ F₁.Adj u w) ∧ ¬ (F₂.Adj u v ∧ F₂.Adj u w)) :
    G.totalChromaticNumber ≤ 6 := by
  have each (F : SimpleGraph V) [DecidableRel F.Adj] (reg : ∀ v, F.degree v = 2)
      (sub : F ≤ G) (b : Bool)
      (sp : ∀ u v w, v ≠ w → side u = side v → side u = side w → ¬(F.Adj u v ∧ F.Adj u w)) :
      Nonempty (FactorPalette G F side b) := by
    let A := atlasOfRegular reg
    have hl (j : F.ConnectedComponent) : ∃ L : Layout V, (A.word side b j).IsRotated L.tags :=
      parse (A.size j) _ (A.three j) (A.noMarkedTriple side b j sp)
    choose L hL using hl
    have hc : F.IsCycles := by
      intro v hv
      rw [← reg v, ← F.card_neighborSet_eq_degree]
      exact Nat.card_eq_fintype_card
    exact factorPalette_of_layouts G side b forest sub hc A L hL
  obtain ⟨P⟩ := each F₁ reg₁ (union ▸ le_sup_left) false (fun u v w hn hv hw => (split u v w hn hv hw).1)
  obtain ⟨Q⟩ := each F₂ reg₂ (union ▸ le_sup_right) true (fun u v w hn hv hw => (split u v w hn hv hw).2)
  exact six_of_factorPalettes G F₁ F₂ side union P Q
end Kostochka.Four
end
section -- DegreeFourParser
namespace Kostochka.Four.Parser
variable {α : Type*}
def NoTwoConsecCyclic (mark : α → Bool) (xs : List α) : Prop :=
  ∀ i : Fin xs.length,
    ¬ (mark xs[i.val] = true ∧
       mark (xs[(i.val + 1) % xs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) = true)
def NoThreeConsecCyclic (mark : α → Bool) (xs : List α) : Prop :=
  ∀ i : Fin xs.length,
    ¬ (mark xs[i.val] = true ∧
       mark (xs[(i.val + 1) % xs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) = true ∧
       mark (xs[(i.val + 2) % xs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) = true)
def NoTwoConsec (mark : α → Bool) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => ¬ (mark a = true ∧ mark b = true) ∧ NoTwoConsec mark (b :: rest)
def NoThreeConsec (mark : α → Bool) : List α → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | a :: b :: c :: rest =>
      ¬ (mark a = true ∧ mark b = true ∧ mark c = true) ∧ NoThreeConsec mark (b :: c :: rest)
theorem noTwoConsec_tail {mark : α → Bool} {a : α} {l : List α}
    (h : NoTwoConsec mark (a :: l)) : NoTwoConsec mark l := by
  cases l with
  | nil => trivial
  | cons b rest => exact h.2
theorem noThreeConsec_tail {mark : α → Bool} {a : α} {l : List α}
    (h : NoThreeConsec mark (a :: l)) : NoThreeConsec mark l := by
  cases l with
  | nil => trivial
  | cons b rest =>
    cases rest with
    | nil => trivial
    | cons c tail => exact h.2
theorem noTwoConsec_of_all_false {mark : α → Bool} {l : List α}
    (h : ∀ x ∈ l, mark x = false) : NoTwoConsec mark l := by
  induction l with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b tail =>
      refine ⟨?_, ih (fun x hx => h x (List.mem_cons_of_mem a hx))⟩
      intro ⟨ha, _⟩
      have haf := h a (List.mem_cons_self ..)
      rw [haf] at ha
      cases ha
theorem noTwoConsec_iff_getElem {mark : α → Bool} {l : List α} :
    NoTwoConsec mark l ↔
      ∀ i (hi : i + 1 < l.length), ¬ (mark l[i] = true ∧ mark l[i + 1] = true) := by
  induction l with
  | nil => simp [NoTwoConsec]
  | cons a rest ih =>
    cases rest with
    | nil => simp [NoTwoConsec]
    | cons b tail =>
      rw [NoTwoConsec, ih]
      constructor
      · intro ⟨hab, hrest⟩ i hi
        cases i with
        | zero => simpa using hab
        | succ j => exact hrest j (by simpa using hi)
      · intro h
        refine ⟨by simpa using h 0 (by simp), fun j hj => ?_⟩
        exact h (j + 1) (by simpa using hj)
theorem noThreeConsec_iff_getElem {mark : α → Bool} {l : List α} :
    NoThreeConsec mark l ↔
      ∀ i (hi : i + 2 < l.length),
        ¬ (mark l[i] = true ∧ mark l[i + 1] = true ∧ mark l[i + 2] = true) := by
  induction l with
  | nil => simp [NoThreeConsec]
  | cons a rest ih =>
    cases rest with
    | nil => simp [NoThreeConsec]
    | cons b tail =>
      cases tail with
      | nil => simp [NoThreeConsec]
      | cons c tail' =>
        rw [NoThreeConsec, ih]
        constructor
        · intro ⟨habc, hrest⟩ i hi
          cases i with
          | zero => simpa using habc
          | succ j => exact hrest j (by simpa using hi)
        · intro h
          refine ⟨by simpa using h 0 (by simp), fun j hj => ?_⟩
          exact h (j + 1) (by simpa using hj)
theorem noTwoConsecCyclic_imp_linear {mark : α → Bool} {xs : List α}
    (h : NoTwoConsecCyclic mark xs) : NoTwoConsec mark xs := by
  rw [noTwoConsec_iff_getElem]
  intro i hi
  have hlt : i < xs.length := by omega
  have hmod : (i + 1) % xs.length = i + 1 := Nat.mod_eq_of_lt hi
  simpa [hmod] using h ⟨i, hlt⟩
theorem noThreeConsecCyclic_imp_linear {mark : α → Bool} {xs : List α}
    (h : NoThreeConsecCyclic mark xs) : NoThreeConsec mark xs := by
  rw [noThreeConsec_iff_getElem]
  intro i hi
  have hlt : i < xs.length := by omega
  have hmod1 : (i + 1) % xs.length = i + 1 := Nat.mod_eq_of_lt (by omega)
  have hmod2 : (i + 2) % xs.length = i + 2 := Nat.mod_eq_of_lt hi
  simpa [hmod1, hmod2] using h ⟨i, hlt⟩
private theorem getElem_rotate_eq (xs : List α) (k i : ℕ) (hi : i < (xs.rotate k).length) :
    (xs.rotate k)[i] =
      xs[(i + k) % xs.length]'(Nat.mod_lt _ (by rw [List.length_rotate] at hi; omega)) := by
  rw [List.getElem_rotate]
private theorem add_mod_add_right (i k d n : ℕ) :
    ((i + d) % n + k) % n = ((i + k) % n + d) % n := by
  rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
theorem noTwoConsecCyclic_rotate {mark : α → Bool} {xs : List α} (k : ℕ)
    (h : NoTwoConsecCyclic mark xs) : NoTwoConsecCyclic mark (xs.rotate k) := by
  intro i
  have hlen : (xs.rotate k).length = xs.length := List.length_rotate xs k
  have hpos : 0 < xs.length := by have := i.isLt; omega
  have hi0 : (xs.rotate k)[i.val] = xs[(i.val + k) % xs.length]'(Nat.mod_lt _ hpos) :=
    getElem_rotate_eq xs k i.val i.isLt
  have hi1 : (xs.rotate k)[(i.val + 1) % (xs.rotate k).length]'(Nat.mod_lt _ (by omega)) =
      xs[((i.val + k) % xs.length + 1) % xs.length]'(Nat.mod_lt _ hpos) := by
    rw [getElem_rotate_eq]
    congr 1
    rw [congrArg ((i.val + 1) % ·) hlen]
    exact add_mod_add_right i.val k 1 xs.length
  rw [hi0, hi1]
  exact h ⟨(i.val + k) % xs.length, Nat.mod_lt _ hpos⟩
theorem noThreeConsecCyclic_rotate {mark : α → Bool} {xs : List α} (k : ℕ)
    (h : NoThreeConsecCyclic mark xs) : NoThreeConsecCyclic mark (xs.rotate k) := by
  intro i
  have hlen : (xs.rotate k).length = xs.length := List.length_rotate xs k
  have hpos : 0 < xs.length := by have := i.isLt; omega
  have hi0 : (xs.rotate k)[i.val] = xs[(i.val + k) % xs.length]'(Nat.mod_lt _ hpos) :=
    getElem_rotate_eq xs k i.val i.isLt
  have hi1 : (xs.rotate k)[(i.val + 1) % (xs.rotate k).length]'(Nat.mod_lt _ (by omega)) =
      xs[((i.val + k) % xs.length + 1) % xs.length]'(Nat.mod_lt _ hpos) := by
    rw [getElem_rotate_eq]
    congr 1
    rw [congrArg ((i.val + 1) % ·) hlen]
    exact add_mod_add_right i.val k 1 xs.length
  have hi2 : (xs.rotate k)[(i.val + 2) % (xs.rotate k).length]'(Nat.mod_lt _ (by omega)) =
      xs[((i.val + k) % xs.length + 2) % xs.length]'(Nat.mod_lt _ hpos) := by
    rw [getElem_rotate_eq]
    congr 1
    rw [congrArg ((i.val + 2) % ·) hlen]
    exact add_mod_add_right i.val k 2 xs.length
  rw [hi0, hi1, hi2]
  exact h ⟨(i.val + k) % xs.length, Nat.mod_lt _ hpos⟩
inductive LabeledGap (α : Type*) where
  | one (u : α)
  | extra (u : α) (rest : LabeledGap α)
  | mark (u m : α) (rest : LabeledGap α)
  deriving DecidableEq, Repr
def LabeledGap.vertices : LabeledGap α → List α
  | .one u => [u]
  | .extra u rest => u :: rest.vertices
  | .mark u m rest => u :: m :: rest.vertices
def LabeledGap.Valid (mark : α → Bool) : LabeledGap α → Prop
  | .one u => mark u = false
  | .extra u rest => mark u = false ∧ rest.Valid mark
  | .mark u m rest => mark u = false ∧ mark m = true ∧ rest.Valid mark
structure LabeledPair (α : Type*) where
  fst : α
  snd : α
  deriving DecidableEq, Repr
def LabeledPair.vertices (p : LabeledPair α) : List α := [p.fst, p.snd]
def LabeledPair.Valid (mark : α → Bool) (p : LabeledPair α) : Prop :=
  mark p.fst = true ∧ mark p.snd = true
def labeledBetween (last : LabeledGap α) : List (LabeledGap α × LabeledPair α) → List α
  | [] => last.vertices
  | (g, p) :: ps => g.vertices ++ (p.vertices ++ labeledBetween last ps)
def BetweenValid (mark : α → Bool) (ps : List (LabeledGap α × LabeledPair α))
    (last : LabeledGap α) : Prop :=
  (∀ gp ∈ ps, gp.1.Valid mark ∧ gp.2.Valid mark) ∧ last.Valid mark
inductive CycleDecomp (α : Type*) where
  | isolated (head : α) (gap : LabeledGap α)
  | paired (first : LabeledPair α) (rest : List (LabeledGap α × LabeledPair α)) (last : LabeledGap α)
  deriving DecidableEq, Repr
def CycleDecomp.vertices : CycleDecomp α → List α
  | .isolated head gap => head :: gap.vertices
  | .paired first rest last => first.vertices ++ labeledBetween last rest
def CycleDecomp.Valid (mark : α → Bool) : CycleDecomp α → Prop
  | .isolated _ gap => gap.Valid mark
  | .paired first rest last => first.Valid mark ∧ BetweenValid mark rest last
def parseGap (mark : α → Bool) :
    (l : List α) → (hne : l ≠ []) →
    mark (l.head hne) = false →
    mark (l.getLast hne) = false →
    NoTwoConsec mark l →
    { g : LabeledGap α // g.vertices = l ∧ g.Valid mark }
  | [], hne, _, _, _ => absurd rfl hne
  | [u], _, hhead, _, _ =>
      ⟨.one u, rfl, hhead⟩
  | u :: v :: rest, hne, hhead, hlast, hno2 =>
      match hv : mark v with
      | false =>
        let ⟨g, hgv, hgval⟩ := parseGap mark (v :: rest) (List.cons_ne_nil _ _)
          (by simpa using hv)
          (by simpa using hlast)
          hno2.2
        ⟨.extra u g, by simp [LabeledGap.vertices, hgv], ⟨by simpa using hhead, hgval⟩⟩
      | true =>
        match rest, hne, hlast, hno2 with
        | [], _, hlast, _ => by simp [hv] at hlast
        | w :: tail, _, hlast, hno2 =>
          have hw : mark w = false := by
            have hvw : ¬ (mark v = true ∧ mark w = true) := hno2.2.1
            cases hmw : mark w
            · rfl
            · exact absurd ⟨hv, hmw⟩ hvw
          let ⟨g, hgv, hgval⟩ := parseGap mark (w :: tail) (List.cons_ne_nil _ _)
            (by simpa using hw)
            (by simpa using hlast)
            hno2.2.2
          ⟨.mark u v g, by simp [LabeledGap.vertices, hgv], ⟨by simpa using hhead, hv, hgval⟩⟩
termination_by l => l.length
private def prependExtra (u : α) :
    List (LabeledGap α × LabeledPair α) × LabeledGap α →
    List (LabeledGap α × LabeledPair α) × LabeledGap α
  | ([], last) => ([], .extra u last)
  | ((g, p) :: ps, last) => ((.extra u g, p) :: ps, last)
private def prependMark (u m : α) :
    List (LabeledGap α × LabeledPair α) × LabeledGap α →
    List (LabeledGap α × LabeledPair α) × LabeledGap α
  | ([], last) => ([], .mark u m last)
  | ((g, p) :: ps, last) => ((.mark u m g, p) :: ps, last)
private theorem labeledBetween_prependExtra (u : α)
    (r : List (LabeledGap α × LabeledPair α) × LabeledGap α) :
    labeledBetween (prependExtra u r).2 (prependExtra u r).1 = u :: labeledBetween r.2 r.1 := by
  rcases r with ⟨ps, last⟩
  cases ps with
  | nil => rfl
  | cons gp tail =>
    obtain ⟨g, p⟩ := gp
    rfl
private theorem labeledBetween_prependMark (u m : α)
    (r : List (LabeledGap α × LabeledPair α) × LabeledGap α) :
    labeledBetween (prependMark u m r).2 (prependMark u m r).1 =
      u :: m :: labeledBetween r.2 r.1 := by
  rcases r with ⟨ps, last⟩
  cases ps with
  | nil => rfl
  | cons gp tail =>
    obtain ⟨g, p⟩ := gp
    rfl
private theorem betweenValid_prependExtra {mark : α → Bool} {u : α}
    {r : List (LabeledGap α × LabeledPair α) × LabeledGap α}
    (hu : mark u = false) (hr : BetweenValid mark r.1 r.2) :
    BetweenValid mark (prependExtra u r).1 (prependExtra u r).2 := by
  rcases r with ⟨ps, last⟩
  cases ps with
  | nil =>
    exact ⟨by simp [prependExtra], ⟨hu, hr.2⟩⟩
  | cons gp tail =>
    obtain ⟨g, p⟩ := gp
    refine ⟨?_, hr.2⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have hgp := hr.1 (g, p) (List.mem_cons_self ..)
      exact ⟨⟨hu, hgp.1⟩, hgp.2⟩
    · exact hr.1 x (List.mem_cons_of_mem _ hx)
private theorem betweenValid_prependMark {mark : α → Bool} {u m : α}
    {r : List (LabeledGap α × LabeledPair α) × LabeledGap α}
    (hu : mark u = false) (hm : mark m = true) (hr : BetweenValid mark r.1 r.2) :
    BetweenValid mark (prependMark u m r).1 (prependMark u m r).2 := by
  rcases r with ⟨ps, last⟩
  cases ps with
  | nil =>
    exact ⟨by simp [prependMark], ⟨hu, hm, hr.2⟩⟩
  | cons gp tail =>
    obtain ⟨g, p⟩ := gp
    refine ⟨?_, hr.2⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have hgp := hr.1 (g, p) (List.mem_cons_self ..)
      exact ⟨⟨hu, hm, hgp.1⟩, hgp.2⟩
    · exact hr.1 x (List.mem_cons_of_mem _ hx)
def parseBetween (mark : α → Bool) :
    (l : List α) → (hne : l ≠ []) →
    mark (l.head hne) = false →
    mark (l.getLast hne) = false →
    NoThreeConsec mark l →
    { r : List (LabeledGap α × LabeledPair α) × LabeledGap α //
        labeledBetween r.2 r.1 = l ∧ BetweenValid mark r.1 r.2 }
  | [], hne, _, _, _ => absurd rfl hne
  | [u], _, hhead, _, _ =>
      ⟨([], .one u), rfl, ⟨by simp, hhead⟩⟩
  | u :: v :: rest, hne, hhead, hlast, hno3 =>
      match hv : mark v with
      | false =>
        let ⟨r, hrv, hrval⟩ := parseBetween mark (v :: rest) (List.cons_ne_nil _ _)
          (by simpa using hv)
          (by simpa using hlast)
          (noThreeConsec_tail hno3)
        ⟨prependExtra u r,
          by rw [labeledBetween_prependExtra, hrv],
          betweenValid_prependExtra (by simpa using hhead) hrval⟩
      | true =>
        match rest, hne, hlast, hno3 with
        | [], _, hlast, _ => by simp [hv] at hlast
        | w :: tail, hne2, hlast, hno3 =>
          match hw : mark w with
          | false =>
            let ⟨r, hrv, hrval⟩ := parseBetween mark (w :: tail) (List.cons_ne_nil _ _)
              (by simpa using hw)
              (by simpa using hlast)
              (noThreeConsec_tail (noThreeConsec_tail hno3))
            ⟨prependMark u v r,
              by rw [labeledBetween_prependMark, hrv],
              betweenValid_prependMark (by simpa using hhead) hv hrval⟩
          | true =>
            match tail, hne2, hlast, hno3 with
            | [], _, hlast, _ => by simp [hw] at hlast
            | x :: tail', _, hlast, hno3 =>
              have hx : mark x = false := by
                have hvwx : ¬ (mark v = true ∧ mark w = true ∧ mark x = true) :=
                  (noThreeConsec_tail hno3).1
                cases hmx : mark x
                · rfl
                · exact absurd ⟨hv, hw, hmx⟩ hvwx
              let ⟨r, hrv, hrval⟩ := parseBetween mark (x :: tail') (List.cons_ne_nil _ _)
                (by simpa using hx)
                (by simpa using hlast)
                (noThreeConsec_tail (noThreeConsec_tail (noThreeConsec_tail hno3)))
              ⟨((.one u, ⟨v, w⟩) :: r.1, r.2),
                by simp [labeledBetween, LabeledGap.vertices, LabeledPair.vertices, hrv],
                ⟨by
                  intro gp hgp
                  rcases List.mem_cons.mp hgp with rfl | hmem
                  · exact ⟨by change mark u = false; simpa using hhead, hv, hw⟩
                  · exact hrval.1 gp hmem,
                 hrval.2⟩⟩
termination_by l => l.length
structure RotatedDecomp (α : Type*) (mark : α → Bool) (xs : List α) where
  shift : ℕ
  shift_lt : shift < xs.length
  decomp : CycleDecomp α
  vertices_eq : decomp.vertices = xs.rotate shift
  valid : decomp.Valid mark
def parseCycle (mark : α → Bool) (xs : List α) (hlen : 2 ≤ xs.length)
    (hno3 : NoThreeConsecCyclic mark xs) : RotatedDecomp α mark xs :=
  match hpair : (List.finRange xs.length).find?
      (fun i => mark xs[i.val] &&
        mark (xs[(i.val + 1) % xs.length]'(Nat.mod_lt _ (by omega)))) with
  | some idx =>
    let ys := xs.rotate idx.val
    have hylen : ys.length = xs.length := List.length_rotate xs idx.val
    have hno3y : NoThreeConsecCyclic mark ys := noThreeConsecCyclic_rotate idx.val hno3
    have hfound : mark xs[idx.val] = true ∧
        mark (xs[(idx.val + 1) % xs.length]'(Nat.mod_lt _ (by omega))) = true := by
      have hp := List.find?_some hpair
      simpa [Bool.and_eq_true] using hp
    have hy0 : mark (ys[0]'(by omega)) = true := by
      have : ys[0]'(by omega) = xs[idx.val] := by
        dsimp only [ys]
        rw [getElem_rotate_eq]
        simp [Nat.mod_eq_of_lt idx.isLt]
      rw [this]; exact hfound.1
    have hy1 : mark (ys[1]'(by omega)) = true := by
      have : ys[1]'(by omega) = xs[(idx.val + 1) % xs.length]'(Nat.mod_lt _ (by omega)) := by
        dsimp only [ys]
        rw [getElem_rotate_eq]
        congr 1
        rw [Nat.add_comm]
      rw [this]; exact hfound.2
    have hlen3 : 3 ≤ ys.length := by
      by_contra hlt3
      have hlen2 : ys.length = 2 := by omega
      have h0 := hno3y ⟨0, by omega⟩
      have hm1 : (0 + 1) % ys.length = 1 := by simp [hlen2]
      have hm2 : (0 + 2) % ys.length = 0 := by simp [hlen2]
      simp only [hm1, hm2] at h0
      exact h0 ⟨hy0, hy1, hy0⟩
    match hys : ys with
    | [] => absurd (by simp [hys] at hlen3) id
    | [_] => absurd (by simp [hys] at hlen3) id
    | [_, _] => absurd (by simp [hys] at hlen3) id
    | a :: b :: c :: tail =>
      have hno3_abc : NoThreeConsecCyclic mark (a :: b :: c :: tail) := hys ▸ hno3y
      have ha : mark a = true := by simpa [hys] using hy0
      have hb : mark b = true := by simpa [hys] using hy1
      have hc : mark c = false := by
        have h0 := hno3_abc ⟨0, by simp⟩
        have hm1 : (0 + 1) % (a :: b :: c :: tail).length = 1 := Nat.mod_eq_of_lt (by simp)
        have hm2 : (0 + 2) % (a :: b :: c :: tail).length = 2 := Nat.mod_eq_of_lt (by simp)
        simp only [hm1, hm2, List.getElem_cons_zero, List.getElem_cons_succ] at h0
        cases hmc : mark c
        · rfl
        · exact absurd ⟨ha, hb, hmc⟩ h0
      have hlast : mark ((c :: tail).getLast (List.cons_ne_nil c tail)) = false := by
        have hn3 : 3 ≤ (a :: b :: c :: tail).length := by simp
        have hlast_idx := hno3_abc ⟨(a :: b :: c :: tail).length - 1, by omega⟩
        have hm1 : ((a :: b :: c :: tail).length - 1 + 1) % (a :: b :: c :: tail).length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hm2 : ((a :: b :: c :: tail).length - 1 + 2) % (a :: b :: c :: tail).length = 1 := by
          have hsum : (a :: b :: c :: tail).length - 1 + 2 = (a :: b :: c :: tail).length + 1 := by
            omega
          rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hgetlast : (a :: b :: c :: tail)[(a :: b :: c :: tail).length - 1]'(by omega) =
            (c :: tail).getLast (List.cons_ne_nil c tail) := by
          rw [← List.getLast_eq_getElem (List.cons_ne_nil a _)]
          simp [List.getLast_cons]
        simp only [hm1, hm2, hgetlast, List.getElem_cons_zero, List.getElem_cons_succ] at hlast_idx
        cases hml : mark ((c :: tail).getLast (List.cons_ne_nil c tail))
        · rfl
        · exact absurd ⟨hml, ha, hb⟩ hlast_idx
      have hno3_rest : NoThreeConsec mark (c :: tail) :=
        noThreeConsec_tail (noThreeConsec_tail (noThreeConsecCyclic_imp_linear hno3_abc))
      let ⟨r, hrv, hrval⟩ := parseBetween mark (c :: tail) (List.cons_ne_nil c tail)
        (by simpa using hc) hlast hno3_rest
      { shift := idx.val
        shift_lt := idx.isLt
        decomp := .paired ⟨a, b⟩ r.1 r.2
        vertices_eq := by
          change [a, b] ++ labeledBetween r.2 r.1 = xs.rotate idx.val
          rw [hrv]
          exact hys.symm
        valid := ⟨⟨ha, hb⟩, hrval⟩ }
  | none =>
    have hno2 : NoTwoConsecCyclic mark xs := by
      intro i
      have hnone := List.find?_eq_none.mp hpair i (List.mem_finRange i)
      intro ⟨h0, h1⟩
      exact hnone (by simp [h0, h1])
    match hmark : (List.finRange xs.length).find? (fun i => mark xs[i.val]) with
    | some idx =>
      let ys := xs.rotate idx.val
      have hylen : ys.length = xs.length := List.length_rotate xs idx.val
      have hno2y : NoTwoConsecCyclic mark ys := noTwoConsecCyclic_rotate idx.val hno2
      have hy0 : mark (ys[0]'(by omega)) = true := by
        have hp := List.find?_some hmark
        have : ys[0]'(by omega) = xs[idx.val] := by
          dsimp only [ys]
          rw [getElem_rotate_eq]
          simp [Nat.mod_eq_of_lt idx.isLt]
        rw [this]; exact hp
      match hys : ys with
      | [] => absurd (by simp [hys] at hylen; omega) id
      | [_] => absurd (by simp [hys] at hylen; omega) id
      | head :: u :: tail =>
        have hno2_hu : NoTwoConsecCyclic mark (head :: u :: tail) := hys ▸ hno2y
        have hhead : mark head = true := by simpa [hys] using hy0
        have hu : mark u = false := by
          have h0 := hno2_hu ⟨0, by simp⟩
          have hm1 : (0 + 1) % (head :: u :: tail).length = 1 := Nat.mod_eq_of_lt (by simp)
          simp only [hm1, List.getElem_cons_zero, List.getElem_cons_succ] at h0
          cases hmu : mark u
          · rfl
          · exact absurd ⟨hhead, hmu⟩ h0
        have hlast : mark ((u :: tail).getLast (List.cons_ne_nil u tail)) = false := by
          have hn2 : 2 ≤ (head :: u :: tail).length := by simp
          have hlast_idx := hno2_hu ⟨(head :: u :: tail).length - 1, by omega⟩
          have hm1 : ((head :: u :: tail).length - 1 + 1) % (head :: u :: tail).length = 0 := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          have hgetlast : (head :: u :: tail)[(head :: u :: tail).length - 1]'(by omega) =
              (u :: tail).getLast (List.cons_ne_nil u tail) := by
            rw [← List.getLast_eq_getElem (List.cons_ne_nil head _)]
            simp [List.getLast_cons]
          simp only [hm1, hgetlast, List.getElem_cons_zero] at hlast_idx
          cases hml : mark ((u :: tail).getLast (List.cons_ne_nil u tail))
          · rfl
          · exact absurd ⟨hml, hhead⟩ hlast_idx
        have hno2_rest : NoTwoConsec mark (u :: tail) :=
          noTwoConsec_tail (noTwoConsecCyclic_imp_linear hno2_hu)
        let ⟨gap, hgv, hgval⟩ := parseGap mark (u :: tail) (List.cons_ne_nil u tail)
          (by simpa using hu) hlast hno2_rest
        { shift := idx.val
          shift_lt := idx.isLt
          decomp := .isolated head gap
          vertices_eq := by
            change head :: gap.vertices = xs.rotate idx.val
            rw [hgv, ← hys]
          valid := hgval }
    | none =>
      have hall_false : ∀ x ∈ xs, mark x = false := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hnone := List.find?_eq_none.mp hmark ⟨i, hi⟩ (List.mem_finRange ⟨i, hi⟩)
        cases hmx : mark xs[i]
        · rfl
        · exact absurd hmx hnone
      match hxs : xs with
      | [] => absurd (by simp [hxs] at hlen) id
      | [_] => absurd (by simp [hxs] at hlen) id
      | head :: u :: tail =>
        have hall_rest : ∀ x ∈ (u :: tail), mark x = false := fun x hx =>
          hall_false x (by rw [hxs]; exact List.mem_cons_of_mem head hx)
        have hu : mark u = false := hall_rest u (List.mem_cons_self ..)
        have hlast : mark ((u :: tail).getLast (List.cons_ne_nil u tail)) = false :=
          hall_rest _ (List.getLast_mem (List.cons_ne_nil u tail))
        let ⟨gap, hgv, hgval⟩ := parseGap mark (u :: tail) (List.cons_ne_nil u tail)
          (by simpa using hu) hlast (noTwoConsec_of_all_false hall_rest)
        { shift := 0
          shift_lt := by simp
          decomp := .isolated head gap
          vertices_eq := by
            change head :: gap.vertices = (head :: u :: tail).rotate 0
            rw [hgv, List.rotate_zero]
          valid := hgval }
theorem finRotate_val_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply]
  change (i.val + 1 % n) % n = _
  rw [Nat.mod_eq_of_lt (show 1 < n by omega)]
theorem finRotate_two_val_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (finRotate n (finRotate n i)).val = (i.val + 2) % n := by
  rw [finRotate_val_eq hn, finRotate_val_eq hn, Nat.mod_add_mod]
theorem noThreeConsecCyclic_ofFn_iff {n : ℕ} (hn : 2 ≤ n) (mark : α → Bool) (v : Fin n → α) :
    NoThreeConsecCyclic mark (List.ofFn v) ↔
      ∀ i : Fin n,
        ¬ (mark (v i) = true ∧
           mark (v (finRotate n i)) = true ∧
           mark (v (finRotate n (finRotate n i))) = true) := by
  constructor
  · intro h i
    have hi := h ⟨i.val, by simp [i.isLt]⟩
    have hrot1 : (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = finRotate n i :=
      Fin.ext (finRotate_val_eq hn i).symm
    have hrot2 : (⟨(i.val + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        finRotate n (finRotate n i) :=
      Fin.ext (finRotate_two_val_eq hn i).symm
    simpa [List.getElem_ofFn, List.length_ofFn, hrot1, hrot2] using hi
  · intro h ⟨i, hi⟩
    have hin : i < n := by simpa [List.length_ofFn] using hi
    have hrot1 : (⟨(i + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = finRotate n ⟨i, hin⟩ :=
      Fin.ext (finRotate_val_eq hn ⟨i, hin⟩).symm
    have hrot2 : (⟨(i + 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        finRotate n (finRotate n ⟨i, hin⟩) :=
      Fin.ext (finRotate_two_val_eq hn ⟨i, hin⟩).symm
    simpa [List.getElem_ofFn, List.length_ofFn, hrot1, hrot2] using h ⟨i, hin⟩
def parseFinCycle {n : ℕ} (hn : 2 ≤ n) (mark : α → Bool) (v : Fin n → α)
    (hno3 : ∀ i : Fin n,
      ¬ (mark (v i) = true ∧
         mark (v (finRotate n i)) = true ∧
         mark (v (finRotate n (finRotate n i))) = true)) :
    RotatedDecomp α mark (List.ofFn v) :=
  parseCycle mark (List.ofFn v) (by simpa [List.length_ofFn] using hn)
    ((noThreeConsecCyclic_ofFn_iff hn mark v).mpr hno3)
end Kostochka.Four.Parser
end
section -- DegreeFourOrdered
namespace Kostochka.Four
open SimpleGraph _root_.Kostochka.Four.Parser
variable {V : Type}
private def adaptGap : LabeledGap (V × Bool) → VertexGap V
  | .one v => .one v.1
  | .extra v g => .extra v.1 (adaptGap g)
  | .mark v w g => .mark v.1 w.1 (adaptGap g)
private theorem adaptGap_tags (g : LabeledGap (V × Bool)) (valid : g.Valid Prod.snd) :
    (adaptGap g).tags = g.vertices := by
  induction g with
  | one v =>
    obtain ⟨v,b⟩ := v
    change b = false at valid
    subst b
    rfl
  | extra v g ih =>
    obtain ⟨v,b⟩ := v
    obtain ⟨hb,hg⟩ := valid
    change b = false at hb
    subst b
    simp [adaptGap, VertexGap.tags, LabeledGap.vertices, ih hg]
  | mark v w g ih =>
    obtain ⟨v,b⟩ := v
    obtain ⟨w,c⟩ := w
    obtain ⟨hb,hc,hg⟩ := valid
    change b = false at hb
    change c = true at hc
    subst b; subst c
    simp [adaptGap, VertexGap.tags, LabeledGap.vertices, ih hg]
private def adaptPair (p : LabeledPair (V × Bool)) : PairV V := (p.fst.1,p.snd.1)
private theorem adaptPair_tags (p : LabeledPair (V × Bool)) (hp : p.Valid Prod.snd) :
    pairTags (adaptPair p) = p.vertices := by
  obtain ⟨⟨x,b⟩,⟨y,c⟩⟩ := p
  obtain ⟨hb,hc⟩ := hp
  change b = true at hb
  change c = true at hc
  subst b; subst c
  rfl
private theorem adaptRest (last : LabeledGap (V × Bool))
    (ps : List (LabeledGap (V × Bool) × LabeledPair (V × Bool)))
    (hp : BetweenValid Prod.snd ps last) :
    restTags (adaptGap last) (ps.map (fun gp => (adaptGap gp.1,adaptPair gp.2))) = labeledBetween last ps := by
  induction ps with
  | nil => exact adaptGap_tags _ hp.2
  | cons h ps ih =>
    obtain ⟨g,p⟩ := h
    obtain ⟨hg,hp'⟩ := hp.1 (g,p) (by simp)
    have tail : BetweenValid Prod.snd ps last := ⟨fun gp hgp => hp.1 gp (by simp [hgp]),hp.2⟩
    simp [restTags,labeledBetween,adaptGap_tags g hg,adaptPair_tags p hp',ih tail]
theorem layout_of_noMarkedTriple (n : ℕ) (f : Fin n → V × Bool) (hn : 3 ≤ n) (ht : NoMarkedTriple f) :
    ∃ L : Layout V, (List.ofFn f).IsRotated L.tags := by
  let r := parseFinCycle (by omega : 2 ≤ n) Prod.snd f ht
  have valid := r.valid
  have hr : (List.ofFn f).IsRotated r.decomp.vertices := ⟨r.shift,r.vertices_eq.symm⟩
  cases hd : r.decomp with
  | isolated v g =>
    have hg : g.Valid Prod.snd := by simpa only [hd, CycleDecomp.Valid] using valid
    refine ⟨.isolated v (adaptGap g),?_⟩
    simpa [hd, CycleDecomp.vertices, Layout.tags, adaptGap_tags g hg] using hr
  | paired p ps last =>
    have hval : p.Valid Prod.snd ∧ BetweenValid Prod.snd ps last := by simpa only [hd, CycleDecomp.Valid] using valid
    refine ⟨.paired (adaptPair p) (ps.map fun gp => (adaptGap gp.1,adaptPair gp.2)) (adaptGap last),?_⟩
    simpa [hd, CycleDecomp.vertices, Layout.tags, adaptPair_tags p hval.1, adaptRest last ps hval.2] using hr
theorem six_of_ordered_factors [Fintype V] [DecidableEq V]
    (G F₁ F₂ : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    (side : V → Bool) (forest : Cut.ForestCut G side) (union : F₁ ⊔ F₂ = G)
    (reg₁ : ∀ v, F₁.degree v = 2) (reg₂ : ∀ v, F₂.degree v = 2)
    (split : ∀ u v w, v ≠ w → side u = side v → side u = side w →
      ¬ (F₁.Adj u v ∧ F₁.Adj u w) ∧ ¬ (F₂.Adj u v ∧ F₂.Adj u w)) :
    G.totalChromaticNumber ≤ 6 :=
  six_of_ordered_factors_with_parser layout_of_noMarkedTriple G F₁ F₂ side forest union reg₁ reg₂ split
end Kostochka.Four
end
section -- FourBound
namespace TotalFive
open SimpleGraph
theorem more_total_colors {V : Type*} {G : SimpleGraph V} {k n : ℕ} (le : k ≤ n)
    (colored : G.TotalColorable k) : G.TotalColorable n := by
  obtain ⟨c, hv, he, hi⟩ := colored
  let f : Fin k ↪ Fin n := Fin.castLEEmb le
  exact ⟨f ∘ c, fun u v h => f.injective.ne (hv u v h), fun e e' hn adj =>
    f.injective.ne (he e e' hn adj), fun v e h => f.injective.ne (hi v e h)⟩
theorem four_regular_bound : RegularBound 4 6 := by
  apply regularBound_of_connected
  intro V _ _ G _ conn reg
  classical
  by_cases small : Fintype.card V ≤ 5
  · exact more_total_colors (by decide : 5 ≤ 6) (five_colors_of_order_le_five G small)
  have ne : Fintype.card V ≠ 5 := fun e => small e.le
  obtain ⟨A,B,cover,apart,hA,hB⟩ :=
    ForestPartition.exists_forest_bipartition_of_connected_four_regular_card_ne_five G conn reg ne
  let side (v : V) := decide (v ∈ A)
  have h (b : Bool) : (G.induce {v | side v = b}).IsAcyclic := by
    cases b
    · have eqn : {v | side v = false} = B := by
        ext v
        have hc : v ∈ A ∪ B := cover.symm ▸ Set.mem_univ v
        have hd : v ∈ A → v ∉ B := fun ha => Set.disjoint_left.mp apart ha
        by_cases ha : v ∈ A
        · simp [side,ha,hd ha]
        · simp [side,ha,hc.resolve_left ha]
      rwa [eqn]
    · have eqn : {v | side v = true} = A := by ext v; simp [side]
      rwa [eqn]
  obtain ⟨c,F₁,F₂,hc,hs,_,h₁,h₂,hl⟩ := Kostochka.Cut.fourFactors G conn reg ⟨side,h⟩
  apply more_total_colors (Kostochka.Four.six_of_ordered_factors G F₁ F₂ c hc hs h₁ h₂ hl)
  exact Nat.sInf_mem (s := {n | G.TotalColorable n}) ⟨_, G.totalColorable_card_add_card⟩
theorem six_colors_of_degree_le_four {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ∀ v, G.degree v ≤ 4) : G.TotalColorable 6 :=
  totalColorable_of_regular four_regular_bound G h
end TotalFive
end

section -- MultiCore
namespace MultFive
open Finset SimpleGraph
structure Multi (V : Type*) where
  count : V → V → ℕ
  symm : ∀ x y, count x y = count y x
  loopless : ∀ x, count x x = 0
namespace Multi
variable {V : Type*} (m : Multi V)
def degree [Fintype V] (v : V) : ℕ := ∑ w, m.count v w
def support : SimpleGraph V where
  Adj v w := 0 < m.count v w
  symm := ⟨fun v w h => by rwa [← m.symm v w]⟩
  loopless := ⟨fun x => by simp [m.loopless]⟩
instance : DecidableRel m.support.Adj := fun x y => inferInstanceAs (Decidable (0 < m.count x y))
def induce (s : Set V) : Multi s where
  count x y := m.count x.val y.val
  symm x y := m.symm x.val y.val
  loopless x := m.loopless x.val
def addEdge [DecidableEq V] (a b : V) (ne : a ≠ b) : Multi V where
  count x y := m.count x y + if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0
  symm x y := by rw [m.symm x y]; congr 2; grind
  loopless x := by simp only [m.loopless, zero_add]; split <;> grind
structure Valid (vc : V → Fin 7) (ec : V → V → Finset (Fin 7)) : Prop where
  symmetric : ∀ x y, ec x y = ec y x
  size : ∀ x y, (ec x y).card = m.count x y
  vertices : ∀ x y, 0 < m.count x y → vc x ≠ vc y
  avoids : ∀ x y, vc x ∉ ec x y
  disjoint : ∀ x y z, y ≠ z → Disjoint (ec x y) (ec x z)
def Colorable : Prop := ∃ vc ec, m.Valid vc ec
theorem Valid.induce {vc ec} (h : m.Valid vc ec) (s : Set V) :
    (m.induce s).Valid (fun x => vc x.val) (fun x y => ec x.val y.val) where
  symmetric x y := h.symmetric x.val y.val
  size x y := h.size x.val y.val
  vertices x y := h.vertices x.val y.val
  avoids x y := h.avoids x.val y.val
  disjoint x y z ne := h.disjoint x.val y.val z.val (fun eq => ne (Subtype.ext eq))
theorem Colorable.induce (h : m.Colorable) (s : Set V) : (m.induce s).Colorable := by
  obtain ⟨vc,ec,h⟩ := h
  exact ⟨_,_, h.induce m s⟩
end Multi
def ofSimple {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : Multi V where
  count x y := if G.Adj x y then 1 else 0
  symm x y := by simp only [G.adj_comm x y]
  loopless x := by simp
theorem degree_ofSimple {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (ofSimple G).degree v = G.degree v := by
  classical
  simp only [Multi.degree, ofSimple, Finset.sum_boole, ← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree]
  rfl
end MultFive
end
section -- MultiHubGlue
namespace MultFive.Multi
open Finset
private theorem alignColors {J P : Type*} [Finite J] (a b : J → P)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ p : Equiv.Perm P, ∀ j, p (a j) = b j := by
  classical
  let _ := Fintype.ofFinite J
  suffices h : ∀ s : Finset J, ∃ p : Equiv.Perm P, ∀ j ∈ s, p (a j) = b j by
    obtain ⟨p,hp⟩ := h univ
    exact ⟨p,fun i => hp i (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p.trans (Equiv.swap (p (a i)) (b i)),?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact Equiv.swap_apply_left _ _
    · have ne : j ≠ i := fun eq => hi (eq ▸ hj)
      rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (p.injective.ne (ha.ne ne))
        ((hp j hj).trans_ne (hb.ne ne)),hp j hj]
private def mark (s : Bool → Finset (Fin 7)) :
    (b : Bool) → s b → (s false ⊕ s true)
  | false => Sum.inl
  | true => Sum.inr
private theorem hubPalette (c : Bool → Fin 7) (s : Bool → Finset (Fin 7))
    (fresh : ∀ b, c b ∉ s b) (space : (s false).card + (s true).card ≤ 6) :
    ∃ p : Bool → Equiv.Perm (Fin 7), p false (c false) = p true (c true) ∧
      ∀ i ∈ s false, ∀ j ∈ s true, p false i ≠ p true j := by
  classical
  let target : Option (s false ⊕ s true) ↪ Fin 7 :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simp; omega))
  let old (b : Bool) : Option (s b) → Fin 7 := Option.elim' (c b) Subtype.val
  have inj (b : Bool) : Function.Injective (old b) := by
    rintro (_ | i) (_ | j) eq
    · rfl
    · change c b = j.val at eq
      exact (fresh b (eq ▸ j.property)).elim
    · change i.val = c b at eq
      exact (fresh b (eq ▸ i.property)).elim
    · exact congrArg some (Subtype.ext eq)
  have mi (b) : Function.Injective (mark s b) := by cases b; exact Sum.inl_injective; exact Sum.inr_injective
  have goal (b) := alignColors (old b) (target ∘ Option.map (mark s b)) (inj b)
    (target.injective.comp (Option.map_injective (mi b)))
  choose p hp using goal
  refine ⟨p,(hp false none).trans (hp true none).symm,?_⟩
  intro i hi j hj eq
  have a := hp false (some ⟨i,hi⟩)
  have b := hp true (some ⟨j,hj⟩)
  have bad := target.injective (a.symm.trans (eq.trans b))
  simp [mark] at bad
variable {V : Type*} [Fintype V] [DecidableEq V]
private theorem wingCount {A : Type*} [DecidableEq A] (x y h : A) (p : A → Bool) (n : ℕ)
    (ne : x ≠ y) (split : x ≠ h → y ≠ h → p x = p y) :
    (if (x = h ∨ p x = false) ∧ (y = h ∨ p y = false) then n else 0) +
    (if (x = h ∨ p x = true) ∧ (y = h ∨ p y = true) then n else 0) = n := by
  by_cases hx : x = h
  · subst x
    cases p y <;> simp [ne.symm]
  by_cases hy : y = h
  · subst y
    cases p x <;> simp [ne]
  have eq := split hx hy
  cases px : p x <;> simp [hx,hy,←eq,px]
theorem glueInducedHub (m : Multi V) (hub : V) (part : V → Bool)
    (split : ∀ x y, 0 < m.count x y → x ≠ hub → y ≠ hub → part x = part y)
    (deg : m.degree hub ≤ 6)
    (wings : ∀ b, (m.induce {v | v = hub ∨ part v = b}).Colorable) : m.Colorable := by
  classical
  let side (b : Bool) (v : V) := v = hub ∨ part v = b
  have here (b) : side b hub := Or.inl rfl
  choose vertex edge good using wings
  let vcol (b : Bool) (x : V) := if h : side b x then vertex b ⟨x,h⟩ else vertex b ⟨hub,here b⟩
  let ecol (b : Bool) (x y : V) := if h : side b x ∧ side b y then edge b ⟨x,h.1⟩ ⟨y,h.2⟩ else ∅
  have size (b x y) : (ecol b x y).card = if side b x ∧ side b y then m.count x y else 0 := by
    by_cases h : side b x ∧ side b y
    · simpa [ecol,h,induce] using (good b).size ⟨x,h.1⟩ ⟨y,h.2⟩
    · simp [ecol,h]
  have sym (b x y) : ecol b x y = ecol b y x := by
    by_cases h : side b x ∧ side b y
    · simpa [ecol,h,h.symm] using (good b).symmetric ⟨x,h.1⟩ ⟨y,h.2⟩
    · have hn := not_congr and_comm |>.mp h
      simp [ecol,h,hn]
  have touch {b x y k} (hit : k ∈ ecol b x y) : side b x ∧ side b y := by
    by_contra hn; simp [ecol,hn] at hit
  have apart (b x y z) (ne : y ≠ z) : Disjoint (ecol b x y) (ecol b x z) := by
    apply disjoint_left.mpr
    intro k hy hz
    have hxy := touch hy
    have hxz := touch hz
    exact disjoint_left.mp ((good b).disjoint ⟨x,hxy.1⟩ ⟨y,hxy.2⟩ ⟨z,hxz.2⟩
      (fun eq => ne (congrArg Subtype.val eq)))
      (by simpa only [ecol,dif_pos hxy] using hy) (by simpa only [ecol,dif_pos hxz] using hz)
  have avoid (b x y) : vcol b x ∉ ecol b x y := by
    intro hit
    obtain ⟨hx,hy⟩ := touch hit
    exact (good b).avoids ⟨x,hx⟩ ⟨y,hy⟩ (by simpa [vcol,ecol,hx,hy] using hit)
  have counts (x y) : (ecol false x y).card + (ecol true x y).card = m.count x y := by
    rw [size,size]
    by_cases pos : 0 < m.count x y
    · have xy : x ≠ y := fun eq => by subst y; simp [m.loopless] at pos
      exact wingCount x y hub part _ xy (split x y pos)
    · have hz : m.count x y = 0 := by omega
      simp [hz]
  let used (b : Bool) := univ.biUnion (ecol b hub)
  have fresh (b : Bool) : vcol b hub ∉ used b := by simpa [used] using avoid b hub
  have space : (used false).card + (used true).card ≤ 6 := by
    have l := card_biUnion_le (s := (univ : Finset V)) (t := ecol false hub)
    have r := card_biUnion_le (s := (univ : Finset V)) (t := ecol true hub)
    have t : ∑ x, (ecol false hub x).card + ∑ x, (ecol true hub x).card = m.degree hub := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => counts hub x
    dsimp [used]; omega
  obtain ⟨p,center,gap⟩ := hubPalette (fun b => vcol b hub) used fresh space
  let vc (x : V) := p (part x) (vcol (part x) x)
  have agree (b x) (h : side b x) : vc x = p b (vcol b x) := by
    rcases h with h | he
    · subst x
      cases hh : part hub <;> cases b <;> simp [vc,hh,center]
    · simp [vc,he]
  let set (b x y) := (ecol b x y).map (p b).toEmbedding
  have clash {b d x y z k} (hb : k ∈ set b x y) (hd : k ∈ set d x z) (bd : b ≠ d) : False := by
    obtain ⟨i,hi,ei⟩ := mem_map.mp hb
    obtain ⟨j,hj,ej⟩ := mem_map.mp hd
    have hx : x = hub := by
      obtain h | h := (touch hi).1
      · exact h
      · obtain h' | h' := (touch hj).1
        · exact h'
        · exact (bd (h.symm.trans h')).elim
    subst x
    have hu : i ∈ used b := mem_biUnion.mpr ⟨y,mem_univ _,hi⟩
    have hv : j ∈ used d := mem_biUnion.mpr ⟨z,mem_univ _,hj⟩
    cases b <;> cases d
    · contradiction
    · exact gap i hu j hv (ei.trans ej.symm)
    · exact gap j hv i hu (ej.trans ei.symm)
    · contradiction
  let ec x y := set false x y ∪ set true x y
  refine ⟨vc,ec,?_⟩
  constructor
  · intro x y; simp only [ec,set,sym _ x y]
  · intro x y
    have dj : Disjoint (set false x y) (set true x y) :=
      disjoint_left.mpr fun _ hl hr => clash hl hr (by decide)
    simpa [ec,card_union_of_disjoint dj,set] using counts x y
  · intro x y pos
    have e : ∃ b, side b x ∧ side b y := by
      by_cases hx : x = hub
      · exact ⟨part y,Or.inl hx,Or.inr rfl⟩
      by_cases hy : y = hub
      · exact ⟨part x,Or.inr rfl,Or.inl hy⟩
      exact ⟨part y,Or.inr (split _ _ pos hx hy),Or.inr rfl⟩
    obtain ⟨b,hx,hy⟩ := e
    rw [agree b x hx,agree b y hy]
    exact (p b).injective.ne (by simpa [vcol,hx,hy] using (good b).vertices ⟨x,hx⟩ ⟨y,hy⟩ pos)
  · intro x y hit
    have bad (b) (h : vc x ∈ set b x y) : False := by
      obtain ⟨i,hi,eq⟩ := mem_map.mp h
      have he := agree b x (touch hi).1
      exact avoid b x y ((p b).injective (eq.trans he) ▸ hi)
    exact (mem_union.mp hit).elim (bad false) (bad true)
  · intro x y z ne
    apply disjoint_left.mpr
    intro k hy hz
    have diff (b) (a : k ∈ set b x y) (c : k ∈ set b x z) : False :=
      disjoint_left.mp (show Disjoint (set b x y) (set b x z) by simpa [set] using apart b x y z ne) a c
    rcases mem_union.mp hy with l | r <;> rcases mem_union.mp hz with l' | r'
    · exact diff false l l'
    · exact clash l r' (by decide)
    · exact clash r l' (by decide)
    · exact diff true r r'
end MultFive.Multi
end
section -- CutGlueTutte
namespace TotalColorFive
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def cutSize (s : Finset V) : ℕ := ∑ v ∈ s, ((G.neighborFinset v) \ s).card
theorem degreeSumOn (s : Finset V) :
    ∑ v ∈ s, G.degree v = 2 * (G.induce (s : Set V)).edgeFinset.card + cutSize G s := by
  classical
  let H := G.induce (s : Set V)
  have atV (v : (s : Set V)) : (H.neighborFinset v).card = ((G.neighborFinset v) ∩ s).card := by
    have h : (H.neighborFinset v).map (.subtype (· ∈ (s : Set V))) = G.neighborFinset v ∩ s := by
      ext x
      simp [H]
    rw [← h, Finset.card_map]
  have inner : (∑ v ∈ s, ((G.neighborFinset v) ∩ s).card) = 2 * H.edgeFinset.card := by
    rw [← H.sum_degrees_eq_twice_card_edges]
    rw [← Finset.sum_attach s]
    exact Finset.sum_congr rfl fun v _ => (atV v).symm
  rw [← inner, cutSize, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  change (G.neighborFinset v).card = _
  rw [Nat.add_comm, Finset.card_sdiff_add_card_inter]
theorem odd_cutSize (regular : ∀ v, G.degree v = 5) {s : Finset V} (h : Odd s.card) :
    Odd (cutSize G s) := by
  have hs := degreeSumOn G s
  simp only [regular, Finset.sum_const, smul_eq_mul] at hs
  obtain ⟨k, hk⟩ := h
  rw [Nat.odd_iff]
  omega
theorem threeSmallOddCounts {ι : Type*} (s : Finset ι) (out : ι → ℕ) (n : ℕ)
    (more : n + 2 ≤ s.card) (odd : ∀ i ∈ s, Odd (out i))
    (room : ∑ i ∈ s, out i ≤ 5 * n) : 3 ≤ (s.filter fun i => out i ≤ 3).card := by
  classical
  have one (i) (hi : i ∈ s) : 5 ≤ out i + (if out i ≤ 3 then 4 else 0) := by
    obtain ⟨k, hk⟩ := odd i hi
    split <;> omega
  have h := Finset.sum_le_sum one
  simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_ite] at h
  omega
private theorem countInto (u : Finset V) :
    (∑ v : V, ((G.neighborFinset v) ∩ u).card) = ∑ w ∈ u, G.degree w := by
  classical
  have row (v) : ((G.neighborFinset v) ∩ u).card = ∑ w ∈ u, if G.Adj w v then 1 else 0 := by
    rw [Finset.sum_boole]
    congr 1
    ext w
    simp [and_comm, G.adj_comm]
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Finset.sum_boole]
  change _ = (G.neighborFinset w).card
  rw [G.neighborFinset_eq_filter]
  simp
private theorem countSeparatedCuts {ι : Type*} (u : Finset V) (s : Finset ι)
    (pieces : ι → Finset V) (disj : (s : Set ι).PairwiseDisjoint pieces)
    (extNbr : ∀ i ∈ s, ∀ v ∈ pieces i, (G.neighborFinset v) \ pieces i ⊆ u) :
    (∑ i ∈ s, cutSize G (pieces i)) ≤ ∑ v ∈ u, G.degree v := by
  classical
  rw [← countInto]
  calc
    _ ≤ ∑ i ∈ s, ∑ v ∈ pieces i, ((G.neighborFinset v) ∩ u).card := by
      exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun v hv =>
        Finset.card_le_card (fun w hw => Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hw).1, extNbr i hi v hv hw⟩)
    _ = ∑ v ∈ s.biUnion pieces, ((G.neighborFinset v) ∩ u).card := (Finset.sum_biUnion disj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
theorem threeSmallOddCuts (regular : ∀ v, G.degree v = 5)
    (unmatched : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) :
    ∃ (u : Finset V) (pieces : Finset (Finset V)), 3 ≤ pieces.card ∧
      (pieces : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ c ∈ pieces, Odd c.card ∧ Disjoint c u ∧ (cutSize G c = 1 ∨ cutSize G c = 3) ∧
        ∀ v ∈ c, (G.neighborFinset v) \ c ⊆ u := by
  classical
  obtain ⟨U, hu⟩ : ∃ U, G.IsTutteViolator U := by
    by_contra! h
    exact unmatched (G.tutte.mpr h)
  let D := (⊤ : G.Subgraph).deleteVerts U
  let H := D.coe
  let : Fintype D.verts := Fintype.ofFinite _
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let u := U.toFinset
  let cs := H.oddComponents.toFinset
  let verts (c : H.ConnectedComponent) : Finset V := c.supp.toFinset.map (Function.Embedding.subtype _)
  have hcard (c) : (verts c).card = c.supp.ncard := by simp only [verts, Finset.card_map, ← Set.ncard_eq_toFinset_card']
  have nons (v : V) (hv : v ∉ U) : v ∈ D.verts := ⟨Set.mem_univ _, hv⟩
  have hmem (c : H.ConnectedComponent) (v : V) : v ∈ verts c ↔ ∃ hv : v ∈ D.verts, H.connectedComponentMk ⟨v,hv⟩ = c := by
    change v ∈ c.supp.toFinset.map (Function.Embedding.subtype _) ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h : w ∈ c.supp := Set.mem_toFinset.mp hw
      exact ⟨w.2, h⟩
    · rintro ⟨h, hh⟩
      have hm : (⟨v,h⟩ : D.verts) ∈ c.supp := hh
      exact ⟨⟨v,h⟩, Set.mem_toFinset.mpr hm, rfl⟩
  have pinj : Function.Injective verts := by
    intro a b hab
    obtain ⟨v,hv⟩ := a.nonempty_supp
    have ha : v.val ∈ verts a := (hmem _ _).mpr ⟨v.property, hv⟩
    obtain ⟨_, hb⟩ := (hmem _ _).mp (hab ▸ ha)
    exact (show H.connectedComponentMk v = a from hv).symm.trans hb
  have dverts {c d : H.ConnectedComponent} (hne : c ≠ d) : Disjoint (verts c) (verts d) := by
    apply Finset.disjoint_left.mpr
    intro v hc hd
    obtain ⟨_, hv⟩ := (hmem _ _).mp hc
    obtain ⟨_, hw⟩ := (hmem _ _).mp hd
    exact hne (hv.symm.trans hw)
  have extNbr (c : H.ConnectedComponent) (v : V) (hv : v ∈ verts c) :
      G.neighborFinset v \ verts c ⊆ u := by
    intro w hw
    obtain ⟨hvw, hnc⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hs, hcomp⟩ := (hmem _ _).mp hv
    by_contra hn
    have hd := nons w (by simpa [u] using hn)
    have ha : H.Adj ⟨v,hs⟩ ⟨w,hd⟩ := by
      exact Subgraph.deleteVerts_adj.mpr ⟨Set.mem_univ _, hs.2, Set.mem_univ _, hd.2, (G.mem_neighborFinset _ _).mp hvw⟩
    exact hnc ((hmem _ _).mpr ⟨hd, (ConnectedComponent.connectedComponentMk_eq_of_adj ha).symm.trans hcomp⟩)
  have hodd (c : H.ConnectedComponent) (h : c ∈ cs) : Odd (verts c).card := by
    rw [hcard]
    exact (Set.mem_toFinset.mp h : c ∈ H.oddComponents)
  have count := countSeparatedCuts G u cs verts (fun _ _ _ _ h => dverts h) (fun c _ => extNbr c)
  simp only [regular, Finset.sum_const, smul_eq_mul] at count
  have ht : u.card < cs.card := by
    simpa only [u, cs, H, D, IsTutteViolator, ← Set.ncard_eq_toFinset_card'] using hu
  have evenOrder : Even (Fintype.card V) := by
    have hs := G.sum_degrees_eq_twice_card_edges
    simp only [regular, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
    rw [Nat.even_iff]
    omega
  have hdiff : Nat.card D.verts + u.card = Fintype.card V := by
    have he : D.verts = Uᶜ := by ext v; simp [D]
    rw [he, Nat.card_coe_set_eq]
    simpa only [u, ← Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card] using U.ncard_compl_add_ncard
  have parity : Odd cs.card ↔ Odd (Nat.card D.verts) := by simpa only [cs, ← Set.ncard_eq_toFinset_card'] using H.odd_ncard_oddComponents
  have more : u.card + 2 ≤ cs.card := by
    rw [Nat.odd_iff, Nat.odd_iff] at parity
    rw [Nat.even_iff] at evenOrder
    omega
  let small := cs.filter fun c => cutSize G (verts c) ≤ 3
  have smallcard : 3 ≤ small.card := threeSmallOddCounts cs _ u.card more
    (fun c hc => odd_cutSize G regular (hodd c hc)) (by simpa [Nat.mul_comm] using count)
  refine ⟨u, small.image verts, ?_, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ pinj]
  · intro a ha b hb hab
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hb
    exact dverts fun h => hab (congrArg verts h)
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨ha, hsize⟩ := Finset.mem_filter.mp ha
    have odd := hodd a ha
    refine ⟨odd, ?_, ?_, extNbr a⟩
    · apply Finset.disjoint_left.mpr
      intro v hv hin
      obtain ⟨hd,_⟩ := (hmem _ _).mp hv
      exact hd.2 (Set.mem_toFinset.mp hin)
    · obtain ⟨k,hk⟩ := odd_cutSize G regular odd
      omega
end TotalColorFive
end
section -- MultiTutte
namespace MultFive.Multi
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (m : Multi V)
def cutSize (s : Finset V) : ℕ := ∑ x ∈ s, ∑ y ∈ sᶜ, m.count x y
omit [Fintype V] in
private theorem even_internal (s : Finset V) : Even (∑ x ∈ s, ∑ y ∈ s, m.count x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s na ih =>
    obtain ⟨k,hk⟩ := ih
    simp only [sum_insert na, m.loopless, zero_add, sum_add_distrib]
    rw [hk]
    refine ⟨(∑ x ∈ s, m.count a x) + k, ?_⟩
    have h : ∑ x ∈ s, m.count x a = ∑ x ∈ s, m.count a x := by
      exact sum_congr rfl fun x _ => m.symm x a
    rw [h]; omega
private theorem degreeSum (s : Finset V) : (∑ x ∈ s, m.degree x) =
    (∑ x ∈ s, ∑ y ∈ s, m.count x y) + m.cutSize s := by
  rw [cutSize, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => (sum_add_sum_compl s (m.count x)).symm
theorem odd_regular_cut (reg : ∀ v, m.degree v = 5) {s : Finset V} (h : Odd s.card) :
    Odd (m.cutSize s) := by
  have a := degreeSum m s
  obtain ⟨k,hk⟩ := even_internal m s
  obtain ⟨l,hl⟩ := h
  simp only [reg, sum_const, smul_eq_mul] at a
  rw [Nat.odd_iff]; omega
private theorem countSeparated {ι : Type*} (u : Finset V) (s : Finset ι)
    (pieces : ι → Finset V) (disj : (s : Set ι).PairwiseDisjoint pieces)
    (external : ∀ i ∈ s, ∀ v ∈ pieces i, (m.support.neighborFinset v) \ pieces i ⊆ u) :
    (∑ i ∈ s, m.cutSize (pieces i)) ≤ ∑ w ∈ u, m.degree w := by
  classical
  calc
    (∑ i ∈ s, m.cutSize (pieces i)) ≤ ∑ i ∈ s, ∑ v ∈ pieces i, ∑ w ∈ u, m.count v w := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro v hv
      apply le_trans (b := ∑ w ∈ (pieces i)ᶜ ∩ u, m.count v w)
      · apply le_of_eq
        apply (Finset.sum_subset Finset.inter_subset_left _).symm
        intro w hw hn
        by_contra nonzero
        have adj : m.support.Adj v w := Nat.pos_of_ne_zero nonzero
        exact hn (mem_inter.mpr ⟨hw, external i hi v hv (mem_sdiff.mpr
          ⟨(m.support.mem_neighborFinset _ _).mpr adj, mem_compl.mp hw⟩)⟩)
      · exact sum_le_sum_of_subset inter_subset_right
    _ = ∑ v ∈ s.biUnion pieces, ∑ w ∈ u, m.count v w := (sum_biUnion disj).symm
    _ ≤ ∑ v : V, ∑ w ∈ u, m.count v w := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun w _ => sum_congr rfl fun v _ => m.symm v w
theorem threeSmallOddCuts (regular : ∀ v, m.degree v = 5)
    (unmatched : ¬ ∃ M : m.support.Subgraph, M.IsPerfectMatching) :
    ∃ (u : Finset V) (pieces : Finset (Finset V)), 3 ≤ pieces.card ∧
      (pieces : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ c ∈ pieces, Odd c.card ∧ Disjoint c u ∧ (m.cutSize c = 1 ∨ m.cutSize c = 3) ∧
        ∀ v ∈ c, (m.support.neighborFinset v) \ c ⊆ u := by
  classical
  obtain ⟨U, hu⟩ : ∃ U, m.support.IsTutteViolator U := by
    by_contra! h
    exact unmatched (m.support.tutte.mpr h)
  let D := (⊤ : m.support.Subgraph).deleteVerts U
  let H := D.coe
  let : Fintype D.verts := Fintype.ofFinite _
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let u := U.toFinset
  let cs := H.oddComponents.toFinset
  let verts (c : H.ConnectedComponent) : Finset V := c.supp.toFinset.map (Function.Embedding.subtype _)
  have hcard (c) : (verts c).card = c.supp.ncard := by simp only [verts, Finset.card_map, ← Set.ncard_eq_toFinset_card']
  have nons (v : V) (hv : v ∉ U) : v ∈ D.verts := ⟨Set.mem_univ _, hv⟩
  have hmem (c : H.ConnectedComponent) (v : V) : v ∈ verts c ↔ ∃ hv : v ∈ D.verts, H.connectedComponentMk ⟨v,hv⟩ = c := by
    change v ∈ c.supp.toFinset.map (Function.Embedding.subtype _) ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h : w ∈ c.supp := Set.mem_toFinset.mp hw
      exact ⟨w.2, h⟩
    · rintro ⟨h, hh⟩
      have hm : (⟨v,h⟩ : D.verts) ∈ c.supp := hh
      exact ⟨⟨v,h⟩, Set.mem_toFinset.mpr hm, rfl⟩
  have pinj : Function.Injective verts := by
    intro a b hab
    obtain ⟨v,hv⟩ := a.nonempty_supp
    have ha : v.val ∈ verts a := (hmem _ _).mpr ⟨v.property, hv⟩
    obtain ⟨_, hb⟩ := (hmem _ _).mp (hab ▸ ha)
    exact (show H.connectedComponentMk v = a from hv).symm.trans hb
  have dverts {c d : H.ConnectedComponent} (hne : c ≠ d) : Disjoint (verts c) (verts d) := by
    apply Finset.disjoint_left.mpr
    intro v hc hd
    obtain ⟨_, hv⟩ := (hmem _ _).mp hc
    obtain ⟨_, hw⟩ := (hmem _ _).mp hd
    exact hne (hv.symm.trans hw)
  have extNbr (c : H.ConnectedComponent) (v : V) (hv : v ∈ verts c) :
      m.support.neighborFinset v \ verts c ⊆ u := by
    intro w hw
    obtain ⟨hvw, hnc⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hs, hcomp⟩ := (hmem _ _).mp hv
    by_contra hn
    have hd := nons w (by simpa [u] using hn)
    have ha : H.Adj ⟨v,hs⟩ ⟨w,hd⟩ := by
      exact Subgraph.deleteVerts_adj.mpr ⟨Set.mem_univ _, hs.2, Set.mem_univ _, hd.2, (m.support.mem_neighborFinset _ _).mp hvw⟩
    exact hnc ((hmem _ _).mpr ⟨hd, (ConnectedComponent.connectedComponentMk_eq_of_adj ha).symm.trans hcomp⟩)
  have hodd (c : H.ConnectedComponent) (h : c ∈ cs) : Odd (verts c).card := by
    rw [hcard]
    exact (Set.mem_toFinset.mp h : c ∈ H.oddComponents)
  have count := countSeparated m u cs verts (fun _ _ _ _ h => dverts h) (fun c _ => extNbr c)
  simp only [regular, Finset.sum_const, smul_eq_mul] at count
  have ht : u.card < cs.card := by
    simpa only [u, cs, H, D, IsTutteViolator, ← Set.ncard_eq_toFinset_card'] using hu
  have evenOrder : Even (Fintype.card V) := by
    have e := even_internal m (univ : Finset V)
    change Even (∑ v : V, m.degree v) at e
    simp only [regular, Finset.sum_const, Finset.card_univ, smul_eq_mul] at e
    rw [Nat.even_iff] at e ⊢
    omega
  have hdiff : Nat.card D.verts + u.card = Fintype.card V := by
    have he : D.verts = Uᶜ := by ext v; simp [D]
    rw [he, Nat.card_coe_set_eq]
    simpa only [u, ← Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card] using U.ncard_compl_add_ncard
  have parity : Odd cs.card ↔ Odd (Nat.card D.verts) := by simpa only [cs, ← Set.ncard_eq_toFinset_card'] using H.odd_ncard_oddComponents
  have more : u.card + 2 ≤ cs.card := by
    rw [Nat.odd_iff, Nat.odd_iff] at parity
    rw [Nat.even_iff] at evenOrder
    omega
  let small := cs.filter fun c => m.cutSize (verts c) ≤ 3
  have smallcard : 3 ≤ small.card := TotalColorFive.threeSmallOddCounts cs _ u.card more
    (fun c hc => odd_regular_cut m regular (hodd c hc)) (by simpa [Nat.mul_comm] using count)
  refine ⟨u, small.image verts, ?_, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ pinj]
  · intro a ha b hb hab
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hb
    exact dverts fun h => hab (congrArg verts h)
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨ha, hsize⟩ := Finset.mem_filter.mp ha
    have odd := hodd a ha
    refine ⟨odd, ?_, ?_, extNbr a⟩
    · apply Finset.disjoint_left.mpr
      intro v hv hin
      obtain ⟨hd,_⟩ := (hmem _ _).mp hv
      exact hd.2 (Set.mem_toFinset.mp hin)
    · obtain ⟨k,hk⟩ := odd_regular_cut m regular odd
      omega
end MultFive.Multi
end
section -- CutGlue
namespace TotalColorFive
private theorem repairCutPair (left right edge : Fin 3 → Fin 7) (j : Fin 3)
    (conflict : left j = right j) (fresh : ∀ k, left j ≠ edge k) :
    ∃ p : Equiv.Perm (Fin 7), (∀ k, p (edge k) = edge k) ∧
      left j ≠ p (right j) ∧ ∀ i, left i ≠ right i → left i ≠ p (right i) := by
  classical
  let a := left j
  let avoid (i : Fin 3) := if left i = a then right i else left i
  let forbidden := Finset.univ.image edge ∪ Finset.univ.image avoid
  have hcard : forbidden.card ≤ 3 + 3 := by
    refine (Finset.card_union_le _ _).trans ?_
    exact Nat.add_le_add ((Finset.card_image_le).trans (by decide : (Finset.univ : Finset (Fin 3)).card ≤ 3))
      ((Finset.card_image_le).trans (by decide : (Finset.univ : Finset (Fin 3)).card ≤ 3))
  obtain ⟨b, hb⟩ : ∃ b : Fin 7, b ∉ forbidden := by
    by_contra! hall
    have h := Finset.card_le_card (show (Finset.univ : Finset (Fin 7)) ⊆ forbidden from fun x _ => hall x)
    simp at h
    omega
  have bEdge (k) : b ≠ edge k := by
    intro h
    exact hb (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩))
  have bAvoid (i) : b ≠ avoid i := by
    intro h
    exact hb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩))
  have ba : b ≠ a := by simpa [avoid, a, ← conflict] using bAvoid j
  refine ⟨Equiv.swap a b, fun k => Equiv.swap_apply_of_ne_of_ne (fresh k).symm (bEdge k).symm, ?_, ?_⟩
  · simpa [← conflict, ← show left j = a from rfl] using ba.symm
  · intro i hi
    by_cases hr : right i = a
    · have hl : left i ≠ a := hr ▸ hi
      have h : left i ≠ b := by simpa [avoid, hl] using (bAvoid i).symm
      simpa [hr] using h
    · by_cases hs : right i = b
      · have hl : left i ≠ a := by
          intro h
          have := bAvoid i
          simp [avoid, h, hs] at this
        simpa [hs] using hl
      · simpa [Equiv.swap_apply_of_ne_of_ne hr hs] using hi
theorem cutPalettePermutation (left right edge : Fin 3 → Fin 7)
    (fresh : ∀ i, left i = right i → ∀ k, left i ≠ edge k) :
    ∃ p : Equiv.Perm (Fin 7), (∀ k, p (edge k) = edge k) ∧ ∀ i, left i ≠ p (right i) := by
  classical
  suffices H : ∀ s : Finset (Fin 3), ∃ p : Equiv.Perm (Fin 7),
      (∀ k, p (edge k) = edge k) ∧ (∀ i ∈ s, left i ≠ p (right i)) ∧
      ∀ i, left i ≠ right i → left i ≠ p (right i) by
    obtain ⟨p, hp, hs, _⟩ := H Finset.univ
    exact ⟨p, hp, fun i => hs i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, fun _ => rfl, by simp, fun _ h => h⟩
  | insert j s hj ih =>
    obtain ⟨p, hp, hs, hi⟩ := ih
    by_cases h : left j = p (right j)
    · have h' : left j = right j := by by_contra hn; exact hi j hn h
      obtain ⟨q, hq, fixj, keep⟩ := repairCutPair left (fun i => p (right i)) edge j h (fresh j h')
      refine ⟨p.trans q, fun k => by simp [hp, hq], ?_, fun i h0 => keep i (hi i h0)⟩
      intro i him
      rcases Finset.mem_insert.mp him with rfl | hmem
      · exact fixj
      · exact keep i (hs i hmem)
    · refine ⟨p, hp, ?_, hi⟩
      intro i him
      rcases Finset.mem_insert.mp him with rfl | hmem
      · exact h
      · exact hs i hmem
theorem glueThreeEdgeCut {V : Type*} (G : SimpleGraph V) (side : Set V)
    (left right : Fin 3 → V) (boundary : Fin 3 → G.edgeSet)
    (vertex : V → Fin 7) (edge : G.edgeSet → Fin 7)
    (cover : ∀ (e : G.edgeSet) (u v : V), u ∈ (e : Sym2 V) → v ∈ (e : Sym2 V) →
      u ∉ side → v ∈ side → ∃ i, left i = u ∧ right i = v ∧ boundary i = e)
    (vertices : ∀ u v, G.Adj u v → (u ∈ side ↔ v ∈ side) → vertex u ≠ vertex v)
    (edges : ∀ e f : G.edgeSet, e ≠ f →
      (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → edge e ≠ edge f)
    (incidence : ∀ v (e : G.edgeSet), v ∈ (e : Sym2 V) → vertex v ≠ edge e)
    (fresh : ∀ i, vertex (left i) = vertex (right i) → ∀ k, vertex (left i) ≠ edge (boundary k)) :
    G.TotalColorable 7 := by
  classical
  obtain ⟨p, hp, sep⟩ := cutPalettePermutation (vertex ∘ left) (vertex ∘ right) (edge ∘ boundary) fresh
  let vc (v : V) := if v ∈ side then p (vertex v) else vertex v
  let ec (e : G.edgeSet) := if ∀ w ∈ (e : Sym2 V), w ∈ side then p (edge e) else edge e
  have atVertex (e : G.edgeSet) (v : V) (hv : v ∈ (e : Sym2 V)) :
      ec e = if v ∈ side then p (edge e) else edge e := by
    by_cases hi : ∀ w ∈ (e : Sym2 V), w ∈ side
    · unfold ec
      rw [if_pos hi, if_pos (hi v hv)]
    · simp only [ec, if_neg hi]
      by_cases hs : v ∈ side
      · rw [if_pos hs]
        push Not at hi
        obtain ⟨u, hu, hout⟩ := hi
        obtain ⟨i, _, _, he⟩ := cover e u v hu hv hout hs
        exact he ▸ (hp i).symm
      · rw [if_neg hs]
  have cross (u v : V) (h : G.Adj u v) (hu : u ∉ side) (hv : v ∈ side) : vc u ≠ vc v := by
    let e : G.edgeSet := ⟨s(u, v), h⟩
    obtain ⟨i, h₁, h₂, _⟩ := cover e u v (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) hu hv
    simpa [vc, hu, hv, Function.comp_def, h₁, h₂] using sep i
  refine ⟨Sum.elim vc ec, ?_, ?_, ?_⟩
  · intro u v huv
    change vc u ≠ vc v
    by_cases hu : u ∈ side <;> by_cases hv : v ∈ side
    · simpa [vc, hu, hv] using vertices u v huv (by simp [hu, hv])
    · exact (cross v u huv.symm hv hu).symm
    · exact cross u v huv hu hv
    · simpa [vc, hu, hv] using vertices u v huv (by simp [hu, hv])
  · intro e f nef hw
    obtain ⟨v, he, hf⟩ := hw
    change ec e ≠ ec f
    rw [atVertex e v he, atVertex f v hf]
    by_cases hv : v ∈ side <;> simpa [hv] using edges e f nef ⟨v, he, hf⟩
  · intro v e he
    change vc v ≠ ec e
    rw [atVertex e v he]
    by_cases hv : v ∈ side <;> simpa [vc, hv] using incidence v e he
end TotalColorFive
end
section -- CutGluePalette
namespace TotalColorFive
structure CutSide where
  vertex : Fin 3 → Fin 7
  avail : Fin 3 → Finset (Fin 7)
  shared : Fin 7
  repeated : Prop
  one_ne_two : vertex 1 ≠ vertex 2
  shared_one : shared ∈ avail 1
  shared_two : shared ∈ avail 2
  vertex_blocked : ∀ i, vertex i ∉ avail i
  room : ∀ i, 2 ≤ (avail i).card
  repeat_room : repeated → 3 ≤ (avail 0).card
  repeat_color : repeated → vertex 0 = vertex 1 ∨ vertex 0 = vertex 2
def CutSide.Allows (s : CutSide) (e : Fin 3 → Fin 7) : Prop :=
  (∀ i, e i ∈ s.avail i) ∧ (s.repeated → e 0 ≠ e 1 ∧ e 0 ≠ e 2)
structure CutPlan (s t : CutSide) (l r : Fin 3 → Fin 7) : Prop where
  left_ok : s.Allows l
  right_ok : t.Allows r
  pattern : ∀ i j, l i = l j ↔ r i = r j
  blocked : ∀ i j, s.vertex i ≠ l j ∨ t.vertex i ≠ r j
private theorem alignPalette (l r : Fin 3 → Fin 7) (pat : ∀ i j, l i = l j ↔ r i = r j) :
    ∃ p : Equiv.Perm (Fin 7), ∀ i, p (r i) = l i := by
  classical
  suffices h : ∀ a : Finset (Fin 3), ∃ p : Equiv.Perm (Fin 7), ∀ i ∈ a, p (r i) = l i by
    obtain ⟨p, hp⟩ := h Finset.univ
    exact ⟨p, fun i => hp i (Finset.mem_univ _)⟩
  intro a
  induction a using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | insert j a _ ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.trans (Equiv.swap (p (r j)) (l j)), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact Equiv.swap_apply_left _ _
    · by_cases he : r i = r j
      · rw [he, (pat i j).mpr he]
        exact Equiv.swap_apply_left _ _
      · have hr := p.injective.ne he
        have hl : p (r i) ≠ l j := by rw [hp i h]; exact fun eq => he ((pat i j).mp eq)
        exact (Equiv.swap_apply_of_ne_of_ne hr hl).trans (hp i h)
theorem CutPlan.renumber {s t : CutSide} {l r : Fin 3 → Fin 7} (h : CutPlan s t l r) :
    ∃ p : Equiv.Perm (Fin 7), (∀ i, p (r i) = l i) ∧ ∀ i, s.vertex i ≠ p (t.vertex i) := by
  obtain ⟨p, hp⟩ := alignPalette l r h.pattern
  have safe (i) (hit : s.vertex i = p (t.vertex i)) (k) : s.vertex i ≠ l k := by
    intro eq
    rcases h.blocked i k with hl | hr
    · exact hl eq
    · exact hr (p.injective (hit.symm.trans (eq.trans (hp k).symm)))
  obtain ⟨q, hq, hs⟩ := cutPalettePermutation s.vertex (p ∘ t.vertex) l safe
  exact ⟨p.trans q, fun i => by simp [hp, hq], hs⟩
private abbrev Plans (s t : CutSide) := ∃ l r, CutPlan s t l r
private theorem plans_symm {s t : CutSide} (h : Plans s t) : Plans t s := by
  obtain ⟨l,r,h⟩ := h
  exact ⟨r,l,h.right_ok,h.left_ok,fun i j => (h.pattern i j).symm,fun i j => (h.blocked i j).symm⟩
private def Compatible (s t : CutSide) (a b : Fin 7) : Prop :=
  (s.vertex 1 ≠ a ∨ t.vertex 1 ≠ b) ∧ (s.vertex 2 ≠ a ∨ t.vertex 2 ≠ b)
private def Picks (s t : CutSide) (a b : Fin 7) : Prop :=
  ∃ x ∈ s.avail 0, x ≠ a ∧ ∃ y ∈ t.avail 0, y ≠ b ∧ Compatible s t x y
private theorem picks_flip {s t : CutSide} {a b : Fin 7} (h : Picks s t a b) : Picks t s b a := by
  obtain ⟨x,hx,hxa,y,hy,hyb,h₁,h₂⟩ := h
  exact ⟨y,hy,hyb,x,hx,hxa,h₁.symm,h₂.symm⟩
private theorem CutSide.other (s : CutSide) (i : Fin 3) (a : Fin 7) : ∃ x ∈ s.avail i, x ≠ a := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (s.room i)
  by_cases h : x = a
  · exact ⟨y,hy,h ▸ hxy.symm⟩
  · exact ⟨x,hx,h⟩
private theorem forcedList {s t : CutSide} {a b : Fin 7} (h : ¬ Picks s t a b) :
    a ∈ s.avail 0 ∧ (s.avail 0).card ≤ 2 := by
  classical
  obtain ⟨y,hy,hyb⟩ := t.other 0 b
  obtain ⟨x,hx,hxa⟩ := s.other 0 a
  have forced (z) (hz : z ∈ s.avail 0) (hza : z ≠ a) :
      (s.vertex 1 = z ∧ t.vertex 1 = y) ∨ (s.vertex 2 = z ∧ t.vertex 2 = y) := by
    by_contra hn
    apply h
    refine ⟨z,hz,hza,y,hy,hyb,?_⟩
    unfold Compatible
    grind
  have same (z) (hz : z ∈ s.avail 0) (hza : z ≠ a) : z = x := by
    have := forced z hz hza
    have := forced x hx hxa
    have := t.one_ne_two
    grind
  have subset : s.avail 0 ⊆ {a,x} := by
    intro z hz
    by_cases hza : z = a
    · simp [hza]
    · simp [same z hz hza]
  refine ⟨?_, (Finset.card_le_card subset).trans (Finset.card_le_two)⟩
  by_contra ha
  have sub : s.avail 0 ⊆ {x} := fun z hz => Finset.mem_singleton.mpr (same z hz (by rintro rfl; exact ha hz))
  have hle := Finset.card_le_card sub
  have hge := s.room 0
  simp only [Finset.card_singleton] at hle
  omega
private theorem CutSide.block {s : CutSide} {i : Fin 3} {a : Fin 7} (ha : a ∈ s.avail i) : s.vertex i ≠ a :=
  fun h => s.vertex_blocked i (h ▸ ha)
private theorem doubleAllowed (s : CutSide) {a : Fin 7} (ha : a ∈ s.avail 0) (hd : a ≠ s.shared) :
    s.Allows ![a,s.shared,s.shared] := by
  constructor
  · intro i
    fin_cases i
    · exact ha
    · exact s.shared_one
    · exact s.shared_two
  · exact fun _ => ⟨hd,hd⟩
private theorem planTwo {s t : CutSide} (start : s.vertex 0 ≠ s.shared ∨ t.vertex 0 ≠ t.shared)
    (h : Picks s t s.shared t.shared) : Plans s t := by
  obtain ⟨a,ha,hsa,b,hb,htb,h₁,h₂⟩ := h
  refine ⟨![a,s.shared,s.shared],![b,t.shared,t.shared],doubleAllowed s ha hsa,doubleAllowed t hb htb,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hsa,htb,hsa.symm,htb.symm]
  · intro i j
    have a₀ := CutSide.block ha
    have a₁ := CutSide.block s.shared_one
    have a₂ := CutSide.block s.shared_two
    fin_cases i <;> fin_cases j <;> first | exact Or.inl a₀ | exact Or.inl a₁ | exact Or.inl a₂ | exact start | exact h₁ | exact h₂
private theorem planOne {s t : CutSide} (h : ¬ Picks s t s.shared t.shared) : Plans s t := by
  have ⟨ha,sa⟩ := forcedList h
  have ⟨hb,sb⟩ := forcedList (fun p => h (picks_flip p))
  have ok (u : CutSide) (h0 : u.shared ∈ u.avail 0) (sz : (u.avail 0).card ≤ 2) :
      u.Allows (fun _ => u.shared) := by
    constructor
    · intro i
      fin_cases i
      · exact h0
      · exact u.shared_one
      · exact u.shared_two
    · intro repeated
      have := u.repeat_room repeated
      omega
  refine ⟨_,_,ok s ha sa,ok t hb sb,fun _ _ => iff_of_true rfl rfl,?_⟩
  intro i j
  exact Or.inl (CutSide.block ((ok s ha sa).1 i))
private theorem plansOfFirst {s t : CutSide} (start : s.vertex 0 ≠ s.shared ∨ t.vertex 0 ≠ t.shared) : Plans s t := by
  by_cases h : Picks s t s.shared t.shared
  · exact planTwo start h
  · exact planOne h
private theorem notRepeated {s : CutSide} (h : s.vertex 0 = s.shared) : ¬ s.repeated := by
  intro hr
  rcases s.repeat_color hr with h₁ | h₂
  · exact CutSide.block s.shared_one (h₁.symm.trans h)
  · exact CutSide.block s.shared_two (h₂.symm.trans h)
private theorem planThree {s t : CutSide} (h₀ : s.vertex 0 = s.shared) (h₀' : t.vertex 0 = t.shared)
    {d e : Fin 7} (hd : d ∈ s.avail 1) (hds : d ≠ s.shared)
    (he : e ∈ t.avail 2) (het : e ≠ t.shared) (h : Picks s t d e) : Plans s t := by
  obtain ⟨a,ha,had,b,hb,hbe,h₁,h₂⟩ := h
  have has : a ≠ s.shared := h₀ ▸ (CutSide.block ha).symm
  have hbt : b ≠ t.shared := h₀' ▸ (CutSide.block hb).symm
  let l := ![a,d,s.shared]
  let r := ![b,t.shared,e]
  have hl : s.Allows l := by
    refine ⟨?_,fun hr => (notRepeated h₀ hr).elim⟩
    intro i
    fin_cases i
    · exact ha
    · exact hd
    · exact s.shared_two
  have hr : t.Allows r := by
    refine ⟨?_,fun hr => (notRepeated h₀' hr).elim⟩
    intro i
    fin_cases i
    · exact hb
    · exact t.shared_one
    · exact he
  refine ⟨l,r,hl,hr,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [l,r,had,hbe,has,hbt,hds,het,had.symm,hbe.symm,has.symm,hbt.symm,hds.symm,het.symm]
  · intro i j
    have h0a := CutSide.block ha
    have h0d : s.vertex 0 ≠ d := h₀.trans_ne hds.symm
    have h0e : t.vertex 0 ≠ e := h₀'.trans_ne het.symm
    have h1d := CutSide.block hd
    have h1s := CutSide.block s.shared_one
    have h2t := CutSide.block t.shared_two
    have h2e := CutSide.block he
    fin_cases i <;> fin_cases j <;> first | exact Or.inl h0a | exact Or.inl h0d | exact Or.inr h0e | exact Or.inl h1d | exact Or.inl h1s | exact Or.inr h2t | exact Or.inr h2e | exact h₁ | exact h₂
theorem boundaryPalette (s t : CutSide) :
    ∃ (l r : Fin 3 → Fin 7) (p : Equiv.Perm (Fin 7)),
      s.Allows l ∧ t.Allows r ∧ (∀ i, p (r i) = l i) ∧ ∀ i, s.vertex i ≠ p (t.vertex i) := by
  classical
  suffices existsPlan : Plans s t by
    obtain ⟨l,r,h⟩ := existsPlan
    obtain ⟨p,align,vertices⟩ := h.renumber
    exact ⟨l,r,p,h.left_ok,h.right_ok,align,vertices⟩
  by_cases hs : s.vertex 0 = s.shared
  · by_cases ht : t.vertex 0 = t.shared
    · obtain ⟨d,hd,hds⟩ := s.other 1 s.shared
      obtain ⟨e,he,hes⟩ := s.other 2 s.shared
      obtain ⟨f,hf,hft⟩ := t.other 1 t.shared
      obtain ⟨g,hg,hgt⟩ := t.other 2 t.shared
      by_cases hde : d = e
      · let s' : CutSide := {s with shared := d, shared_one := hd, shared_two := hde ▸ he}
        obtain ⟨l,r,h⟩ := plansOfFirst (s := s') (t := t) (Or.inl (hs.trans_ne hds.symm))
        exact ⟨l,r,h.left_ok,h.right_ok,h.pattern,h.blocked⟩
      by_cases hfg : f = g
      · let t' : CutSide := {t with shared := f, shared_one := hf, shared_two := hfg ▸ hg}
        obtain ⟨l,r,h⟩ := plansOfFirst (s := s) (t := t') (Or.inr (ht.trans_ne hft.symm))
        exact ⟨l,r,h.left_ok,h.right_ok,h.pattern,h.blocked⟩
      by_cases pick : Picks s t d g
      · exact planThree hs ht hd hds hg hgt pick
      by_cases reverse : Picks t s f e
      · exact plans_symm (planThree ht hs hf hft he hes reverse)
      have hsa := (forcedList (fun p => reverse (picks_flip p))).1
      have hta := (forcedList reverse).1
      exact planThree hs ht hd hds hg hgt
        ⟨e,hsa,Ne.symm hde,f,hta,hfg,Or.inr (CutSide.block hf),Or.inl (CutSide.block he)⟩
    · exact plansOfFirst (Or.inr ht)
  · exact plansOfFirst (Or.inl hs)
end TotalColorFive
end
section -- MultiCutGlue
namespace MultFive.Multi
open Finset TotalColorFive
variable {V : Type*} [DecidableEq V] {m : Multi V}
private def atPair (a b x y : V) : Prop := (x = a ∧ y = b) ∨ (x = b ∧ y = a)
private instance (a b x y : V) : Decidable (atPair a b x y) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))
private theorem removeExtra (a b : V) (ab : a ≠ b) (given : (m.addEdge a b ab).Colorable) :
    ∃ vc ec, ∃ c : Fin 7, m.Valid vc ec ∧ vc a ≠ vc b ∧
      vc a ≠ c ∧ vc b ≠ c ∧ (∀ x, c ∉ ec a x) ∧ (∀ x, c ∉ ec b x) := by
  classical
  obtain ⟨vc,old,h⟩ := given
  have countAB : (old a b).card = m.count a b + 1 := by simpa [addEdge] using h.size a b
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (old a b).card by omega)
  have hc' : c ∈ old b a := by rwa [h.symmetric b a]
  let ec x y := if atPair a b x y then (old x y).erase c else old x y
  have small (x y : V) : ec x y ⊆ old x y := by dsimp [ec]; split; exact erase_subset _ _; exact Subset.rfl
  have picked {x y} (hab : atPair a b x y) : c ∈ old x y := by
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
  have valid : m.Valid vc ec := {
    symmetric := by
      intro x y
      have eq : atPair a b x y ↔ atPair a b y x := by unfold atPair; grind
      simp [ec,eq,h.symmetric x y]
    size := by
      intro x y
      have sz := h.size x y
      change (old x y).card = m.count x y + if atPair a b x y then 1 else 0 at sz
      by_cases hp : atPair a b x y
      · simp only [ec,if_pos hp,card_erase_of_mem (picked hp)]
        simp only [if_pos hp] at sz
        omega
      · simpa [ec,hp] using sz
    vertices := by
      intro x y pos
      apply h.vertices
      change 0 < m.count x y + _
      omega
    avoids := fun x y hit => h.avoids x y (small x y hit)
    disjoint := fun x y z ne => (h.disjoint x y z ne).mono (small x y) (small x z) }
  refine ⟨vc,ec,c,valid,h.vertices a b (by simp [addEdge]),fun eq => h.avoids a b (eq ▸ hc),
    fun eq => h.avoids b a (eq ▸ hc'),?_,?_⟩
  · intro x hx; by_cases eq : x = b
    · subst x; simp [ec,atPair] at hx
    · exact Finset.disjoint_left.mp (h.disjoint a b x (Ne.symm eq)) hc (small a x hx)
  · intro x hx; by_cases eq : x = a
    · subst x; simp [ec,atPair] at hx
    · exact Finset.disjoint_left.mp (h.disjoint b a x (Ne.symm eq)) hc' (small b x hx)
variable [Fintype V]
private def free (vc : V → Fin 7) (ec : V → V → Finset (Fin 7)) (x : V) : Finset (Fin 7) :=
  (insert (vc x) (univ.biUnion (ec x)))ᶜ
omit [DecidableEq V] in
private theorem roomAt {vc ec} (h : m.Valid vc ec) (v : V) :
    6 ≤ (free vc ec v).card + m.degree v := by
  have hi := card_insert_le (vc v) (univ.biUnion (ec v))
  have hj := card_biUnion_le (s := (univ : Finset V)) (t := ec v)
  simp only [h.size] at hj
  simp only [free,card_compl,Fintype.card_fin]
  unfold degree
  omega
private structure Prepared (m : Multi V) (ep : Fin 3 → V) where
  vc : V → Fin 7
  ec : V → V → Finset (Fin 7)
  valid : m.Valid vc ec
  side : CutSide
  vertex : ∀ i, side.vertex i = vc (ep i)
  avail : ∀ i, side.avail i = free vc ec (ep i)
  repeated : side.repeated ↔ ep 0 = ep 1 ∨ ep 0 = ep 2
private theorem prepare (ep : Fin 3 → V) (ne : ep 1 ≠ ep 2)
    (deg : ∀ i, m.degree (ep i) ≤ 4)
    (repeatDegree : ep 0 = ep 1 ∨ ep 0 = ep 2 → m.degree (ep 0) ≤ 3)
    (color : (m.addEdge (ep 1) (ep 2) ne).Colorable) : Nonempty (Prepared m ep) := by
  classical
  obtain ⟨vc,ec,c,h,vne,v1,v2,f1,f2⟩ := removeExtra _ _ ne color
  refine ⟨⟨vc,ec,h, {
    vertex := vc ∘ ep
    avail := fun i => free vc ec (ep i)
    shared := c
    repeated := ep 0 = ep 1 ∨ ep 0 = ep 2
    one_ne_two := vne
    shared_one := by simp [free,Ne.symm v1,f1]
    shared_two := by simp [free,Ne.symm v2,f2]
    vertex_blocked := by simp [free]
    room := fun i => by have := roomAt h (ep i); have := deg i; omega
    repeat_room := fun rep => by have := roomAt h (ep 0); have := repeatDegree rep; omega
    repeat_color := fun rep => rep.imp (congrArg vc) (congrArg vc)
    },fun _ => rfl, fun _ => rfl, Iff.rfl⟩⟩
private theorem rename {W : Type*} {g : Multi W} {vc ec} (h : g.Valid vc ec) (p : Equiv.Perm (Fin 7)) :
    g.Valid (p ∘ vc) (fun x y => (ec x y).map p.toEmbedding) where
  symmetric x y := congrArg _ (h.symmetric x y)
  size x y := by simp [h.size]
  vertices x y pos := p.injective.ne (h.vertices _ _ pos)
  avoids x y := by simpa using h.avoids x y
  disjoint x y z ne := by simpa using h.disjoint x y z ne
private theorem separateColors {W : Type*} (ep : Fin 3 → W) (distinct : ep 1 ≠ ep 2)
    {s : CutSide} (rep : s.repeated ↔ ep 0 = ep 1 ∨ ep 0 = ep 2)
    {c : Fin 3 → Fin 7} (ok : s.Allows c) (i j : Fin 3) (ne : i ≠ j) (hit : ep i = ep j) :
    c i ≠ c j := by
  have c01 (h : ep 0 = ep 1) := (ok.2 (rep.mpr (Or.inl h))).1
  have c02 (h : ep 0 = ep 2) := (ok.2 (rep.mpr (Or.inr h))).2
  fin_cases i <;> fin_cases j <;> grind
private theorem free_ne {W : Type*} [Fintype W] {vc : W → Fin 7} {ec} {v} {k}
    (hk : k ∈ free vc ec v) : vc v ≠ k ∧ ∀ w, k ∉ ec v w := by
  simpa [free,ne_comm] using hk
variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
def cutIndices (left : Fin 3 → L) (right : Fin 3 → R) (x : L) (y : R) : Finset (Fin 3) :=
  univ.filter (fun i => left i = x ∧ right i = y)
private theorem assemble (m : Multi (L ⊕ R)) {ml : Multi L} {mr : Multi R}
    (left : Fin 3 → L) (right : Fin 3 → R) (nl : left 1 ≠ left 2) (nr : right 1 ≠ right 2)
    (pl : Prepared ml left) (pr : Prepared mr right)
    (insideL : ∀ x y, m.count (.inl x) (.inl y) = ml.count x y)
    (insideR : ∀ x y, m.count (.inr x) (.inr y) = mr.count x y)
    (crossCount : ∀ x y, m.count (.inl x) (.inr y) = (cutIndices left right x y).card) :
    m.Colorable := by
  classical
  obtain ⟨l,r,p,hl,hr,align,sep⟩ := boundaryPalette pl.side pr.side
  have rightColor := rename pr.valid p
  let cross x y := (cutIndices left right x y).image l
  have mem (x y k) : k ∈ cross x y ↔ ∃ i, left i = x ∧ right i = y ∧ l i = k := by
    simp [cross,cutIndices,and_assoc]
  have freeL i := free_ne ((pl.avail i) ▸ hl.1 i)
  have freeR i := free_ne ((pr.avail i) ▸ hr.1 i)
  have matchL {i j} (ne : i ≠ j) (hit : left i = left j) : l i ≠ l j :=
    separateColors _ nl pl.repeated hl _ _ ne hit
  have matchR {i j} (ne : i ≠ j) (hit : right i = right j) : l i ≠ l j := by
    rw [← align,← align]
    exact p.injective.ne (separateColors _ nr pr.repeated hr _ _ ne hit)
  have crossSize (x y) : (cross x y).card = m.count (.inl x) (.inr y) := by
    rw [crossCount]
    apply card_image_of_injOn
    intro i hi j hj eq
    by_contra ne
    have hi' := (mem_filter.mp hi).2.1
    have hj' := (mem_filter.mp hj).2.1
    exact matchL ne (hi'.trans hj'.symm) eq
  have vertices (x y) (pos : 0 < m.count (.inl x) (.inr y)) : pl.vc x ≠ p (pr.vc y) := by
    rw [crossCount] at pos
    obtain ⟨i,hi⟩ := card_pos.mp pos
    obtain ⟨rfl,rfl⟩ := (mem_filter.mp hi).2
    simpa [pl.vertex,pr.vertex] using sep i
  have avoidL x y : pl.vc x ∉ cross x y := by
    intro h; obtain ⟨i,rfl,rfl,eq⟩ := (mem _ _ _).mp h
    exact (freeL i).1 eq.symm
  have avoidR x y : p (pr.vc y) ∉ cross x y := by
    intro h; obtain ⟨i,rfl,rfl,eq⟩ := (mem _ _ _).mp h
    exact (freeR i).1 (p.injective (eq.symm.trans (align i).symm))
  have mixedL (x z : L) (y : R) : Disjoint (pl.ec x z) (cross x y) := by
    apply disjoint_left.mpr
    intro k hk hit
    obtain ⟨i,rfl,rfl,rfl⟩ := (mem _ _ _).mp hit
    exact (freeL i).2 _ hk
  have mixedR (y z : R) (x : L) : Disjoint ((pr.ec y z).map p.toEmbedding) (cross x y) := by
    apply disjoint_left.mpr
    intro k hk hit
    obtain ⟨i,rfl,rfl,rfl⟩ := (mem _ _ _).mp hit
    rw [←align] at hk
    exact (freeR i).2 _ (by simpa using hk)
  have crossL (x : L) (y z : R) (ne : y ≠ z) : Disjoint (cross x y) (cross x z) := by
    apply disjoint_left.mpr
    intro k hk hit
    obtain ⟨i,hi,hiy,rfl⟩ := (mem _ _ _).mp hk
    obtain ⟨j,hj,hjz,eq⟩ := (mem _ _ _).mp hit
    exact matchL (i := i) (j := j) (fun ij => ne (hiy.symm.trans ((congrArg right ij).trans hjz))) (hi.trans hj.symm) eq.symm
  have crossR (y : R) (x z : L) (ne : x ≠ z) : Disjoint (cross x y) (cross z y) := by
    apply disjoint_left.mpr
    intro k hk hit
    obtain ⟨i,hix,hi,rfl⟩ := (mem _ _ _).mp hk
    obtain ⟨j,hjz,hj,eq⟩ := (mem _ _ _).mp hit
    exact matchR (i := i) (j := j) (fun ij => ne (hix.symm.trans ((congrArg left ij).trans hjz))) (hi.trans hj.symm) eq.symm
  let vc := Sum.elim pl.vc (p ∘ pr.vc)
  let ec : L ⊕ R → L ⊕ R → Finset (Fin 7)
    | .inl x, .inl y => pl.ec x y
    | .inr x, .inr y => (pr.ec x y).map p.toEmbedding
    | .inl x, .inr y | .inr y, .inl x => cross x y
  refine ⟨vc,ec,?_⟩
  constructor
  · rintro (x | x) (y | y)
    · exact pl.valid.symmetric _ _
    · rfl
    · rfl
    · exact rightColor.symmetric _ _
  · rintro (x | x) (y | y)
    · exact (pl.valid.size _ _).trans (insideL _ _).symm
    · exact crossSize _ _
    · exact (crossSize _ _).trans (m.symm _ _)
    · exact (rightColor.size _ _).trans (insideR _ _).symm
  · rintro (x | x) (y | y) pos
    · exact pl.valid.vertices _ _ (insideL _ _ ▸ pos)
    · exact vertices x y pos
    · exact (vertices y x (m.symm _ _ ▸ pos)).symm
    · exact rightColor.vertices _ _ (insideR _ _ ▸ pos)
  · rintro (x | x) (y | y)
    · exact pl.valid.avoids _ _
    · exact avoidL x y
    · exact avoidR y x
    · exact rightColor.avoids _ _
  · rintro (x | x) (y | y) (z | z) ne
    · exact pl.valid.disjoint _ _ _ (fun eq => ne (congrArg Sum.inl eq))
    · exact mixedL _ _ _
    · exact (mixedL _ _ _).symm
    · exact crossL _ _ _ (fun eq => ne (congrArg Sum.inr eq))
    · exact crossR _ _ _ (fun eq => ne (congrArg Sum.inl eq))
    · exact (mixedR _ _ _).symm
    · exact mixedR _ _ _
    · exact rightColor.disjoint _ _ _ (fun eq => ne (congrArg Sum.inr eq))
omit [Fintype L] in
private theorem sumIndices (left : Fin 3 → L) (right : Fin 3 → R) (x : L) :
    ∑ y, (cutIndices left right x y).card = (univ.filter (fun i => left i = x)).card := by
  classical
  calc
    _ = ∑ y : R, ∑ i : Fin 3, if left i = x ∧ right i = y then (1 : ℕ) else 0 := by simp [cutIndices]
    _ = ∑ i : Fin 3, ∑ y : R, if left i = x ∧ right i = y then (1 : ℕ) else 0 := sum_comm
    _ = ∑ i : Fin 3, if left i = x then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : left i = x <;> simp [h]
    _ = _ := by simp
omit [Fintype R] in
private theorem sumIndices' (left : Fin 3 → L) (right : Fin 3 → R) (y : R) :
    ∑ x, (cutIndices left right x y).card = (univ.filter (fun i => right i = y)).card := by
  have swap (x : L) : cutIndices left right x y = cutIndices right left y x := by simp [cutIndices,and_comm]
  simp only [swap,sumIndices]
private theorem prepareOfBound {W : Type*} [Fintype W] [DecidableEq W]
    (g : Multi W) (ep : Fin 3 → W) (ne : ep 1 ≠ ep 2)
    (bound : ∀ v, g.degree v + (univ.filter (fun i => ep i = v)).card ≤ 5)
    (color : (g.addEdge (ep 1) (ep 2) ne).Colorable) : Nonempty (Prepared g ep) := by
  classical
  apply prepare ep ne _ _ color
  · intro i
    have hp : 0 < (univ.filter (fun j => ep j = ep i)).card := card_pos.mpr ⟨i,by simp⟩
    have := bound (ep i)
    omega
  · intro rep
    have hp : 1 < (univ.filter (fun j => ep j = ep 0)).card := by
      rcases rep with h | h
      · exact one_lt_card.mpr ⟨0,by simp,1,by simp [h],by decide⟩
      · exact one_lt_card.mpr ⟨0,by simp,2,by simp [h],by decide⟩
    have := bound (ep 0)
    omega
private def parts (part : V → Bool) :
    {v // part v = false} ⊕ {v // part v = true} ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := if hv : part v = false then .inl ⟨v,hv⟩ else .inr ⟨v,by simpa using hv⟩
  left_inv := by rintro (⟨v,hv⟩ | ⟨v,hv⟩) <;> simp [hv]
  right_inv := by intro v; by_cases h : part v = false <;> simp [h]
private def along {A B : Type*} (m : Multi A) (f : B ≃ A) : Multi B where
  count x y := m.count (f x) (f y)
  symm x y := m.symm (f x) (f y)
  loopless x := m.loopless (f x)
private theorem pushColor {A B : Type*} (m : Multi A) (f : B ≃ A) (h : (along m f).Colorable) :
    m.Colorable := by
  obtain ⟨vc,ec,valid⟩ := h
  refine ⟨vc ∘ f.symm,fun x y => ec (f.symm x) (f.symm y),?_⟩
  constructor
  · exact fun _ _ => valid.symmetric _ _
  · intro x y
    simpa [along] using valid.size (f.symm x) (f.symm y)
  · intro x y pos
    exact valid.vertices _ _ (by simpa [along] using pos)
  · exact fun _ _ => valid.avoids _ _
  · exact fun _ _ _ ne => valid.disjoint _ _ _ (f.symm.injective.ne ne)
private theorem wingBudget (m : Multi V) (part : V → Bool)
    (ep : ∀ b : Bool, Fin 3 → {v // part v = b})
    (crossCount : ∀ (x : {v // part v = false}) (y : {v // part v = true}),
        m.count x.val y.val = (cutIndices (ep false) (ep true) x y).card)
    (degreeBound : ∀ v, m.degree v ≤ 5)
    (b : Bool) (v : {v // part v = b}) :
    (m.induce {v | part v = b}).degree v +
      (univ.filter (fun i => ep b i = v)).card ≤ 5 := by
  classical
  let ml := m.induce {v | part v = false}
  let mr := m.induce {v | part v = true}
  let q := parts part
  let whole := along m q
  have split (v) : (whole.degree v) =
      ∑ x : {v // part v = false}, m.count (q v) x.val +
      ∑ y : {v // part v = true}, m.count (q v) y.val := by
    simp [whole,degree,along,Fintype.sum_sum_type,q,parts]
  have bound (v) : whole.degree v ≤ 5 := by
    have eq : whole.degree v = m.degree (q v) := q.sum_comp (fun w => m.count (q v) w)
    rw [eq]
    exact degreeBound _
  have lbound (x : {v // part v = false}) :
      ml.degree x + (univ.filter (fun i => ep false i = x)).card ≤ 5 := by
    have h := bound (.inl x)
    rw [split] at h
    change ml.degree x + ∑ y : {v // part v = true}, m.count x.val y.val ≤ 5 at h
    simpa only [crossCount,sumIndices] using h
  have rbound (y : {v // part v = true}) :
      mr.degree y + (univ.filter (fun i => ep true i = y)).card ≤ 5 := by
    have h := bound (.inr y)
    rw [split] at h
    change (∑ x : {v // part v = false}, m.count y.val x.val) + mr.degree y ≤ 5 at h
    rw [Nat.add_comm] at h
    simpa only [m.symm y.val,crossCount,sumIndices'] using h
  cases b
  · exact lbound v
  · exact rbound v
private theorem degreeExtra {W : Type*} [Fintype W] [DecidableEq W]
    (g : Multi W) (a b : W) (ne : a ≠ b) (x : W) :
    (g.addEdge a b ne).degree x = g.degree x + if x = a ∨ x = b then 1 else 0 := by
  unfold degree addEdge
  simp only [sum_add_distrib]
  congr 1
  by_cases ha : x = a
  · subst x; simp [ne]
  by_cases hb : x = b
  · subst x; simp [ne.symm]
  simp [ha,hb]
theorem threeCutWingDegree (m : Multi V) (part : V → Bool)
    (ep : ∀ b : Bool, Fin 3 → {v // part v = b})
    (distinct : ∀ b, ep b 1 ≠ ep b 2)
    (crossCount : ∀ (x : {v // part v = false}) (y : {v // part v = true}),
        m.count x.val y.val = (cutIndices (ep false) (ep true) x y).card)
    (degreeBound : ∀ v, m.degree v ≤ 5)
    (b : Bool) (v : {v // part v = b}) :
    ((m.induce {v | part v = b}).addEdge (ep b 1) (ep b 2) (distinct b)).degree v ≤ 5 := by
  have h := wingBudget m part ep crossCount degreeBound b v
  rw [degreeExtra]
  by_cases hit : v = ep b 1 ∨ v = ep b 2
  · have hp : 0 < (univ.filter (fun i => ep b i = v)).card :=
      card_pos.mpr (hit.elim (fun h => ⟨1,by simp [h]⟩) (fun h => ⟨2,by simp [h]⟩))
    simp only [if_pos hit]
    omega
  · simp only [if_neg hit]
    omega
theorem glueThreeCut (m : Multi V) (part : V → Bool)
    (ep : ∀ b : Bool, Fin 3 → {v // part v = b})
    (distinct : ∀ b, ep b 1 ≠ ep b 2)
    (crossCount : ∀ (x : {v // part v = false}) (y : {v // part v = true}),
        m.count x.val y.val = (cutIndices (ep false) (ep true) x y).card)
    (degreeBound : ∀ v, m.degree v ≤ 5)
    (wings : ∀ b, ((m.induce {v | part v = b}).addEdge (ep b 1) (ep b 2) (distinct b)).Colorable) :
    m.Colorable := by
  classical
  let ml := m.induce {v | part v = false}
  let mr := m.induce {v | part v = true}
  let q := parts part
  let whole := along m q
  have lbound := wingBudget m part ep crossCount degreeBound false
  have rbound := wingBudget m part ep crossCount degreeBound true
  obtain ⟨pl⟩ := prepareOfBound ml _ (distinct false) lbound (wings false)
  obtain ⟨pr⟩ := prepareOfBound mr _ (distinct true) rbound (wings true)
  exact pushColor m q (assemble whole _ _ (distinct false) (distinct true) pl pr
      (fun _ _ => rfl) (fun _ _ => rfl) crossCount)
end MultFive.Multi
end
section -- CutGlueAssemble
namespace TotalColorFive
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
structure ThreeEdgeCut (G : SimpleGraph V) where
  side : V → Bool
  left : Fin 3 → V
  right : Fin 3 → V
  edge : Fin 3 → G.edgeSet
  unique : Function.Injective edge
  edge_ends : ∀ i, (edge i : Sym2 V) = s(left i, right i)
  side_left : ∀ i, side (left i) = false
  side_right : ∀ i, side (right i) = true
  left_distinct : left 1 ≠ left 2
  right_distinct : right 1 ≠ right 2
  cover : ∀ (e : G.edgeSet) (u v : V), u ∈ (e : Sym2 V) → v ∈ (e : Sym2 V) →
    side u = false → side v = true → ∃ i, edge i = e
variable (C : ThreeEdgeCut G)
def ThreeEdgeCut.Interior (C : ThreeEdgeCut G) (e : G.edgeSet) : Prop := ∀ i, C.edge i ≠ e
def ThreeEdgeCut.endpoint (C : ThreeEdgeCut G) (b : Bool) (i : Fin 3) : V :=
  if b then C.right i else C.left i
private theorem ThreeEdgeCut.identifyEndpoint (i : Fin 3) (v : V) (hv : v ∈ (C.edge i : Sym2 V)) :
    C.endpoint (C.side v) i = v := by
  rw [C.edge_ends i] at hv
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · simp [ThreeEdgeCut.endpoint,C.side_left]
  · simp [ThreeEdgeCut.endpoint,C.side_right]
private noncomputable def ThreeEdgeCut.edgeColor (C : ThreeEdgeCut G) (orig : G.edgeSet → Fin 7)
    (newColor : Fin 3 → Fin 7) (e : G.edgeSet) : Fin 7 := by
  classical
  exact if h : ∃ i, C.edge i = e then newColor h.choose else orig e
private theorem ThreeEdgeCut.colorOn (orig : G.edgeSet → Fin 7) (newColor : Fin 3 → Fin 7) (i : Fin 3) :
    C.edgeColor orig newColor (C.edge i) = newColor i := by
  classical
  let h : ∃ j, C.edge j = C.edge i := ⟨i,rfl⟩
  simp only [ThreeEdgeCut.edgeColor, dif_pos h, C.unique h.choose_spec]
private theorem ThreeEdgeCut.colorOff (orig : G.edgeSet → Fin 7) (newColor : Fin 3 → Fin 7)
    (e : G.edgeSet) (h : C.Interior e) : C.edgeColor orig newColor e = orig e := by
  classical
  exact dif_neg (not_exists.mpr h)
private theorem clashFree {s : CutSide} {col : Fin 3 → Fin 7} (hc : s.Allows col)
    (ep : Fin 3 → V) (distinct : ep 1 ≠ ep 2)
    (repeatOf : ep 0 = ep 1 ∨ ep 0 = ep 2 → s.repeated) (i j : Fin 3) (hne : i ≠ j)
    (hit : ep i = ep j) : col i ≠ col j := by
  have c01 (h : ep 0 = ep 1) : col 0 ≠ col 1 := (hc.2 (repeatOf (Or.inl h))).1
  have c02 (h : ep 0 = ep 2) : col 0 ≠ col 2 := (hc.2 (repeatOf (Or.inr h))).2
  fin_cases i <;> fin_cases j <;> grind
theorem gluePreparedSides (C : ThreeEdgeCut G) (s : Bool → CutSide)
    (vc : V → Fin 7) (ec : G.edgeSet → Fin 7)
    (vEnds : ∀ b i, vc (C.endpoint b i) = (s b).vertex i)
    (repeatOf : ∀ b, C.endpoint b 0 = C.endpoint b 1 ∨ C.endpoint b 0 = C.endpoint b 2 → (s b).repeated)
    (vertices : ∀ v w, G.Adj v w → C.side v = C.side w → vc v ≠ vc w)
    (edges : ∀ (e f : G.edgeSet), C.Interior e → C.Interior f → e ≠ f →
      (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → ec e ≠ ec f)
    (incident : ∀ v (e : G.edgeSet), C.Interior e → v ∈ (e : Sym2 V) → vc v ≠ ec e)
    (available : ∀ b i (e : G.edgeSet), C.Interior e → C.endpoint b i ∈ (e : Sym2 V) → ec e ∉ (s b).avail i) :
    G.TotalColorable 7 := by
  classical
  obtain ⟨l,r,p,hl,hr,align,separate⟩ := boundaryPalette (s false) (s true)
  let colors (b : Bool) : Fin 3 → Fin 7 := if b then r else l
  let rename (b : Bool) : Equiv.Perm (Fin 7) := if b then p else Equiv.refl _
  have ok (b : Bool) : (s b).Allows (colors b) := by cases b <;> assumption
  let atEnd (e : G.edgeSet) (b : Bool) := rename b (C.edgeColor ec (colors b) e)
  have crossSame (e : G.edgeSet) (i : Fin 3) (hi : C.edge i = e) : atEnd e false = atEnd e true := by
    subst e
    simpa [atEnd,rename,colors,C.colorOn] using (align i).symm
  have edgeConsistent (e : G.edgeSet) (v w : V) (hv : v ∈ (e : Sym2 V)) (hw : w ∈ (e : Sym2 V)) :
      atEnd e (C.side v) = atEnd e (C.side w) := by
    cases hv' : C.side v <;> cases hw' : C.side w
    · rfl
    · obtain ⟨i,hi⟩ := C.cover e v w hv hw hv' hw'; exact crossSame e i hi
    · obtain ⟨i,hi⟩ := C.cover e w v hw hv hw' hv'; exact (crossSame e i hi).symm
    · rfl
  let edgeOut (e : G.edgeSet) := atEnd e (C.side e.val.out.1)
  have actual (e : G.edgeSet) (v : V) (hv : v ∈ (e : Sym2 V)) : edgeOut e = atEnd e (C.side v) :=
    edgeConsistent e _ v (Sym2.out_fst_mem _) hv
  have vbnd (u v : V) (h : G.Adj u v) (hu : C.side u = false) (hv : C.side v = true) : vc u ≠ p (vc v) := by
    let e : G.edgeSet := ⟨s(u,v),h⟩
    have eu : u ∈ (e : Sym2 V) := Sym2.mem_mk_left _ _
    have ev : v ∈ (e : Sym2 V) := Sym2.mem_mk_right _ _
    obtain ⟨i,hi⟩ := C.cover e u v eu ev hu hv
    have hx := C.identifyEndpoint i u (hi ▸ eu)
    have hy := C.identifyEndpoint i v (hi ▸ ev)
    rw [hu] at hx; rw [hv] at hy
    rw [← hx,← hy,vEnds,vEnds]
    exact separate i
  have onEdge (e : G.edgeSet) (h : ¬ C.Interior e) : ∃ i, C.edge i = e := by
    simpa [ThreeEdgeCut.Interior] using h
  have mixed (e : G.edgeSet) (i : Fin 3) (v : V) (he : C.Interior e)
      (hv : v ∈ (e : Sym2 V)) (hi : v ∈ (C.edge i : Sym2 V)) :
      ec e ≠ colors (C.side v) i := by
    intro eq
    have endeq := C.identifyEndpoint i v hi
    have hm : C.endpoint (C.side v) i ∈ (e : Sym2 V) := by rwa [endeq]
    have hbad := available (C.side v) i e he hm
    exact hbad (eq ▸ (ok _).1 i)
  refine ⟨Sum.elim (fun v => rename (C.side v) (vc v)) edgeOut, ?_, ?_, ?_⟩
  · intro u v huv
    change rename (C.side u) (vc u) ≠ rename (C.side v) (vc v)
    by_cases h : C.side u = C.side v
    · rw [h]; exact (rename _).injective.ne (vertices _ _ huv h)
    · cases hu : C.side u <;> cases hv : C.side v
      · exact (h (hu.trans hv.symm)).elim
      · exact vbnd u v huv hu hv
      · exact (vbnd v u huv.symm hv hu).symm
      · exact (h (hu.trans hv.symm)).elim
  · intro e f nef meet
    obtain ⟨v,he,hf⟩ := meet
    change edgeOut e ≠ edgeOut f
    rw [actual e v he,actual f v hf]
    apply (rename _).injective.ne
    by_cases ei : C.Interior e <;> by_cases fi : C.Interior f
    · rw [C.colorOff _ _ e ei,C.colorOff _ _ f fi]
      exact edges e f ei fi nef ⟨v,he,hf⟩
    · obtain ⟨i,rfl⟩ := onEdge f fi
      rw [C.colorOff _ _ e ei,C.colorOn]
      exact mixed e i v ei he hf
    · obtain ⟨i,rfl⟩ := onEdge e ei
      rw [C.colorOn,C.colorOff _ _ f fi]
      exact (mixed f i v fi hf he).symm
    · obtain ⟨i,rfl⟩ := onEdge e ei
      obtain ⟨j,rfl⟩ := onEdge f fi
      rw [C.colorOn,C.colorOn]
      refine clashFree (ok _) (C.endpoint (C.side v)) ?_ (repeatOf _) i j (fun eq => nef (congrArg _ eq))
        ((C.identifyEndpoint i v he).trans (C.identifyEndpoint j v hf).symm)
      cases C.side v
      · exact C.left_distinct
      · exact C.right_distinct
  · intro v e he
    change rename (C.side v) (vc v) ≠ edgeOut e
    rw [actual e v he]
    apply (rename _).injective.ne
    by_cases hi : C.Interior e
    · rw [C.colorOff _ _ _ hi]
      exact incident v e hi he
    · obtain ⟨i,rfl⟩ := onEdge e hi
      rw [C.colorOn]
      have hh := vEnds (C.side v) i
      rw [C.identifyEndpoint i v he] at hh
      intro same
      exact (s _).vertex_blocked i (hh ▸ same ▸ (ok _).1 i)
end TotalColorFive
end
section -- CutGlueLayout
namespace TotalColorFive
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def cutSide (s : Finset V) (v : V) : Bool := decide (v ∉ s)
def cutPairs (s : Finset V) : Finset (V × V) := (s ×ˢ sᶜ).filter (fun e => G.Adj e.1 e.2)
private theorem memCutPair (s : Finset V) (v w : V) :
    (v,w) ∈ cutPairs G s ↔ v ∈ s ∧ w ∉ s ∧ G.Adj v w := by simp [cutPairs, and_assoc]
theorem cardCutPairs (s : Finset V) : (cutPairs G s).card = cutSize G s := by
  classical
  unfold cutPairs cutSize
  have hs : ((s ×ˢ sᶜ).filter (fun v : V × V => G.Adj v.1 v.2)).card =
      ∑ v ∈ s ×ˢ sᶜ, if G.Adj v.1 v.2 then 1 else 0 := by simp
  rw [hs, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro v hv
  simp only [Finset.sum_boole, Nat.cast_id]
  apply congrArg Finset.card
  ext w
  simp [and_comm]
private theorem cutSize_compl (s : Finset V) : cutSize G sᶜ = cutSize G s := by
  rw [← cardCutPairs, ← cardCutPairs]
  apply Finset.card_bij' (fun a _ => a.swap) (fun a _ => a.swap)
  all_goals (rintro ⟨a,b⟩ h; simp_all [cutPairs,G.adj_comm])
theorem nontrivialSmallCut (regular : ∀ v, G.degree v = 5) (s : Finset V)
    (pos : 0 < cutSize G s) (small : cutSize G s < 5) : 2 ≤ s.card ∧ 2 ≤ sᶜ.card := by
  classical
  have side (t : Finset V) (hpos : 0 < cutSize G t) (hsmall : cutSize G t < 5) : 2 ≤ t.card := by
    by_contra! hn
    rcases Nat.eq_zero_or_pos t.card with hz | hp
    · have := Finset.card_eq_zero.mp hz
      simp [this,cutSize] at hpos
    · have eq : t.card = 1 := by omega
      obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp eq
      have hcut : cutSize G {v} = G.degree v := by
        have hleave : G.neighborFinset v \ {v} = G.neighborFinset v := by
          ext w
          by_cases h : w = v <;> simp [h]
        simp [cutSize,hleave]
      rw [hcut,regular] at hsmall
      omega
  exact ⟨side s pos small, side sᶜ (by rwa [cutSize_compl]) (by rwa [cutSize_compl])⟩
theorem hubWingSmall (s : Finset V) (sizeL : 2 ≤ s.card) (sizeR : 2 ≤ sᶜ.card)
    (hub : V) (b : Bool) :
    Fintype.card {v : V // v = hub ∨ cutSide s v = b} < Fintype.card V := by
  classical
  have other (t : Finset V) (sz : 2 ≤ t.card) : ∃ w ∈ t, w ≠ hub := by
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp sz
    by_cases eq : x = hub
    · exact ⟨y,hy,fun hyh => hxy (eq.trans hyh.symm)⟩
    · exact ⟨x,hx,eq⟩
  cases b with
  | false =>
    obtain ⟨w,hw,ne⟩ := other _ sizeR
    exact Fintype.card_subtype_lt (x := w) (by simpa [cutSide,ne] using Finset.mem_compl.mp hw)
  | true =>
    obtain ⟨w,hw,ne⟩ := other _ sizeL
    exact Fintype.card_subtype_lt (x := w) (by simpa [cutSide,ne] using hw)
def SplitsAtHub (s : Finset V) (hub : V) : Prop :=
  ∀ ⦃v w⦄, G.Adj v w → v ≠ hub → w ≠ hub → cutSide s v = cutSide s w
omit [Fintype V] [DecidableRel G.Adj] in
private theorem hubOfTouch (s : Finset V) (hub : V)
    (touch : ∀ a b, a ∈ s → b ∉ s → G.Adj a b → a = hub ∨ b = hub) : SplitsAtHub G s hub := by
  intro v w adj hv hw
  by_cases hvs : v ∈ s <;> by_cases hws : w ∈ s
  · simp [cutSide,hvs,hws]
  · exact ((touch _ _ hvs hws adj).elim hv hw).elim
  · exact ((touch _ _ hws hvs adj.symm).elim hw hv).elim
  · simp [cutSide,hvs,hws]
omit [Fintype V] in
theorem matchingPair {I : Type*} (L R : I → V)
    (wideL : ∃ i j, L i ≠ L j) (wideR : ∃ i j, R i ≠ R j) :
    ∃ i j, L i ≠ L j ∧ R i ≠ R j := by
  obtain ⟨i,j,hL⟩ := wideL
  by_cases hR : R i = R j
  · obtain ⟨u,v,h⟩ := wideR
    obtain ⟨k,hk⟩ : ∃ k, R k ≠ R i := by by_contra! hn; exact h ((hn u).trans (hn v).symm)
    by_cases eq : L k = L i
    · exact ⟨k,j,eq.trans_ne hL,fun he => hk (he.trans hR.symm)⟩
    · exact ⟨k,i,eq,hk⟩
  · exact ⟨i,j,hL,hR⟩
theorem reindex (i j : Fin 3) (hij : i ≠ j) :
    ∃ p : Equiv.Perm (Fin 3), p 1 = i ∧ p 2 = j := by
  let f := Equiv.swap (1 : Fin 3) i
  have hf : f 1 = i := Equiv.swap_apply_left _ _
  have ne : i ≠ f 2 := by rw [← hf]; exact f.injective.ne (by decide)
  refine ⟨f.trans (Equiv.swap (f 2) j), ?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (f 2) j (f 1) = i
  rw [hf,Equiv.swap_apply_of_ne_of_ne ne hij]
theorem smallCutLayout (s : Finset V) (hsize : cutSize G s = 1 ∨ cutSize G s = 3) :
    (∃ hub, SplitsAtHub G s hub) ∨ ∃ C : ThreeEdgeCut G, C.side = cutSide s := by
  classical
  by_cases hub : ∃ hub, SplitsAtHub G s hub
  · exact Or.inl hub
  right
  let P := cutPairs G s
  have ps : P.card = cutSize G s := cardCutPairs G s
  have good (x : P) := (memCutPair G s x.val.1 x.val.2).mp x.property
  have hL : ∃ i j : P, i.val.1 ≠ j.val.1 := by
    by_contra! hn
    have hp : 0 < P.card := by omega
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hp
    apply hub
    refine ⟨z.1,hubOfTouch G s _ (fun a b ha hb adj => Or.inl ?_)⟩
    exact hn ⟨(a,b),(memCutPair G s a b).mpr ⟨ha,hb,adj⟩⟩ ⟨z,hz⟩
  have hR : ∃ i j : P, i.val.2 ≠ j.val.2 := by
    by_contra! hn
    have hp : 0 < P.card := by omega
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hp
    apply hub
    refine ⟨z.2,hubOfTouch G s _ (fun a b ha hb adj => Or.inr ?_)⟩
    exact hn ⟨(a,b),(memCutPair G s a b).mpr ⟨ha,hb,adj⟩⟩ ⟨z,hz⟩
  obtain ⟨i,j,hl,hr⟩ := matchingPair (fun x : P => x.val.1) (fun x => x.val.2) hL hR
  have card3 : P.card = 3 := by
    have hgt := Finset.one_lt_card.mpr ⟨i.val,i.property,j.val,j.property,fun h => hl (congrArg Prod.fst h)⟩
    omega
  let e := (Fintype.equivFinOfCardEq (show Fintype.card P = 3 by simpa only [Fintype.card_coe] using card3)).symm
  obtain ⟨p,hp1,hp2⟩ := reindex (e.symm i) (e.symm j) (e.symm.injective.ne (fun h => hl (congrArg (fun a : P => a.val.1) h)))
  let ord := p.trans e
  have o1 : ord 1 = i := by simp [ord,hp1]
  have o2 : ord 2 = j := by simp [ord,hp2]
  let L (k) := (ord k).val.1
  let R (k) := (ord k).val.2
  let bnd (k) : G.edgeSet := ⟨s(L k, R k),(good (ord k)).2.2⟩
  refine ⟨{
    side := cutSide s
    left := L
    right := R
    edge := bnd
    unique := ?_
    edge_ends := fun _ => rfl
    side_left := ?_
    side_right := ?_
    left_distinct := ?_
    right_distinct := ?_
    cover := ?_ },rfl⟩
  · intro a b h
    have he := congrArg Subtype.val h
    change s(L a,R a) = s(L b,R b) at he
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ord.injective (Subtype.ext (Prod.ext h₁ h₂))
    · have ha : L a ∈ s := (good (ord a)).1
      have hb : R b ∉ s := (good (ord b)).2.1
      exact (hb (h₁ ▸ ha)).elim
  · intro k; simp [cutSide,L,(good (ord k)).1]
  · intro k; simp [cutSide,R,(good (ord k)).2.1]
  · simpa only [L,o1,o2] using hl
  · simpa only [R,o1,o2] using hr
  · intro edge a b ha hb sa sb
    have hain : a ∈ s := by simpa [cutSide] using sa
    have hbout : b ∉ s := by simpa [cutSide] using sb
    obtain ⟨w,hw⟩ := Sym2.mem_iff_exists.mp ha
    have hbw : b = w := (Sym2.mem_iff.mp (hw ▸ hb)).resolve_left (fun eq => hbout (eq ▸ hain))
    have he : edge.val = s(a,b) := by rwa [hbw]
    have adj : G.Adj a b := G.mem_edgeSet.mp (he ▸ edge.property)
    let v : P := ⟨(a,b),(memCutPair G s _ _).mpr ⟨hain,hbout,adj⟩⟩
    obtain ⟨k,hk⟩ := ord.surjective v
    refine ⟨k,Subtype.ext ?_⟩
    simpa [bnd,L,R,hk,v] using he.symm
end TotalColorFive
end
section -- MultiSmallCut
namespace MultFive.Multi
open Finset TotalColorFive
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
private abbrev W (s : Finset V) (b : Bool) := {v // cutSide s v = b}
private abbrev Copies (m : Multi V) (s : Finset V) :=
  (x : W s false) × (y : W s true) × Fin (m.count x.val y.val)
private theorem cardCopies (m : Multi V) (s : Finset V) :
    Fintype.card (Copies m s) = m.cutSize s := by
  classical
  let l : W s false ≃ s := Equiv.subtypeEquivRight (fun v => by simp [cutSide])
  let r : W s true ≃ ↥(sᶜ : Finset V) := Equiv.subtypeEquivRight (fun v => by simp [cutSide])
  simp only [Copies,Fintype.card_sigma,Fintype.card_fin]
  calc
    _ = ∑ x : W s false, ∑ y : ↥(sᶜ : Finset V), m.count x.val y.val := by
      apply sum_congr rfl
      intro x _
      exact r.sum_comp (fun y => m.count x.val y.val)
    _ = ∑ x : s, ∑ y : ↥(sᶜ : Finset V), m.count x.val y.val :=
      l.sum_comp (fun x => ∑ y : ↥(sᶜ : Finset V), m.count x.val y.val)
    _ = _ := by
      change (∑ x ∈ s.attach, ∑ y ∈ sᶜ.attach, m.count x.val y.val) = _
      simp_rw [sum_attach sᶜ (m.count _)]
      exact sum_attach s (fun x => ∑ y ∈ sᶜ, m.count x y)
private def Splits (m : Multi V) (s : Finset V) (hub : V) : Prop :=
  ∀ x y, 0 < m.count x y → x ≠ hub → y ≠ hub → cutSide s x = cutSide s y
omit [Fintype V] in
private theorem hubOfTouch (m : Multi V) (s : Finset V) (hub : V)
    (touch : ∀ z : Copies m s, z.1.val = hub ∨ z.2.1.val = hub) : Splits m s hub := by
  intro x y pos xh yh
  by_contra diff
  cases hx : cutSide s x <;> cases hy : cutSide s y
  · exact diff (hx.trans hy.symm)
  · exact (touch ⟨⟨x,hx⟩,⟨y,hy⟩,⟨0,pos⟩⟩).elim xh yh
  · exact (touch ⟨⟨y,hy⟩,⟨x,hx⟩,⟨0,m.symm x y ▸ pos⟩⟩).elim yh xh
  · exact diff (hx.trans hy.symm)
private theorem countOrdering (m : Multi V) (s : Finset V) (e : Fin 3 ≃ Copies m s)
    (x : W s false) (y : W s true) :
    m.count x.val y.val =
    (cutIndices (fun i => (e i).1) (fun i => (e i).2.1) x y).card := by
  classical
  let f (v : Copies m s) : ℕ := if v.1 = x ∧ v.2.1 = y then 1 else 0
  have h : (∑ z : Copies m s, f z) = m.count x.val y.val := by
    calc
      _ = ∑ a : W s false, ∑ b : W s true, ∑ _k : Fin (m.count a.val b.val),
            if a = x ∧ b = y then (1 : ℕ) else 0 := by
        rw [Fintype.sum_sigma]
        apply sum_congr rfl
        intro a _
        rw [Fintype.sum_sigma]
      _ = _ := by simp [sum_ite_irrel,ite_and]
  rw [←h,←e.sum_comp f]
  simp [cutIndices,f]
private theorem layout (m : Multi V) (s : Finset V) (size : m.cutSize s = 1 ∨ m.cutSize s = 3) :
    (∃ hub, Splits m s hub) ∨
    ∃ ep : ∀ b, Fin 3 → W s b, (∀ b, ep b 1 ≠ ep b 2) ∧
      ∀ x y, m.count x.val y.val = (cutIndices (ep false) (ep true) x y).card := by
  classical
  by_cases hub : ∃ hub, Splits m s hub
  · exact Or.inl hub
  right
  have sz := cardCopies m s
  have nonempty : Nonempty (Copies m s) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨base⟩ := nonempty
  let L (z : Copies m s) := z.1.val
  let R (z : Copies m s) := z.2.1.val
  have hl : ∃ i j, L i ≠ L j := by
    by_contra! hn
    exact hub ⟨L base,hubOfTouch m s _ (fun z => Or.inl (hn z base))⟩
  have hr : ∃ i j, R i ≠ R j := by
    by_contra! hn
    exact hub ⟨R base,hubOfTouch m s _ (fun z => Or.inr (hn z base))⟩
  obtain ⟨u,v,hu,hv⟩ := matchingPair L R hl hr
  have uv : u ≠ v := fun eq => hu (congrArg L eq)
  have gt := Fintype.one_lt_card_iff.mpr ⟨u,v,uv⟩
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (Copies m s) = 3 by omega)).symm
  obtain ⟨p,h1,h2⟩ := reindex (e.symm u) (e.symm v) (e.symm.injective.ne uv)
  let ord := p.trans e
  have o1 : ord 1 = u := by simp [ord,h1]
  have o2 : ord 2 = v := by simp [ord,h2]
  let ep : (b : Bool) → Fin 3 → W s b
    | false,i => (ord i).1
    | true,i => (ord i).2.1
  refine ⟨ep,?_,countOrdering m s ord⟩
  intro b hi
  cases b
  · change (ord 1).1 = (ord 2).1 at hi
    rw [o1,o2] at hi
    exact hu (congrArg Subtype.val hi)
  · change (ord 1).2.1 = (ord 2).2.1 at hi
    rw [o1,o2] at hi
    exact hv (congrArg Subtype.val hi)
omit [DecidableEq V] in
theorem induce_degree_le (m : Multi V) (s : Set V) [Fintype s] (x : s) :
    (m.induce s).degree x ≤ m.degree x.val := by
  classical
  let e := Function.Embedding.subtype (· ∈ s)
  calc
    _ = ∑ y ∈ univ.map e, m.count x.val y := by simp [degree,induce,e]
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
def SmallerColorable (n : ℕ) : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X] (g : Multi X),
    Fintype.card X < n → (∀ v, g.degree v ≤ 5) → g.Colorable
private theorem ofHub (m : Multi V) (part : V → Bool) (h : V)
    (split : ∀ x y, 0 < m.count x y → x ≠ h → y ≠ h → part x = part y)
    (small : ∀ b, Fintype.card {v // v = h ∨ part v = b} < Fintype.card V)
    (bound : ∀ v, m.degree v ≤ 5) (ih : SmallerColorable.{u} (Fintype.card V)) : m.Colorable := by
  apply glueInducedHub m h part split (by have := bound h; omega)
  intro b
  exact ih (m.induce _) (small b) (fun v => (induce_degree_le m _ v).trans (bound _))
theorem colorable_of_small_cut (m : Multi V) (s : Finset V)
    (size : m.cutSize s = 1 ∨ m.cutSize s = 3)
    (leftSize : 2 ≤ s.card) (rightSize : 2 ≤ sᶜ.card)
    (bound : ∀ v, m.degree v ≤ 5) (ih : SmallerColorable.{u} (Fintype.card V)) : m.Colorable := by
  classical
  obtain ⟨hub,hs⟩ | ⟨ep,dis,cross⟩ := layout m s size
  · exact ofHub m _ hub hs (hubWingSmall s leftSize rightSize hub) bound ih
  apply glueThreeCut m (cutSide s) ep dis cross bound
  intro b
  apply ih _ _ (threeCutWingDegree m _ ep dis cross bound b)
  cases b
  · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < sᶜ.card by omega)
    exact Fintype.card_subtype_lt (x := z) (by simp [cutSide,mem_compl.mp hz])
  · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < s.card by omega)
    exact Fintype.card_subtype_lt (x := z) (by simp [cutSide,hz])
private theorem splitWingOrders (s : Finset V) (h : V)
    (left : ∃ v ∈ s, v ≠ h) (right : ∃ v ∉ s, v ≠ h) :
    ∀ b, Fintype.card {v // v = h ∨ cutSide s v = b} < Fintype.card V := by
  intro b
  cases b
  · obtain ⟨v,hv,ne⟩ := right
    exact Fintype.card_subtype_lt (x := v) (by simp [ne,cutSide,hv])
  · obtain ⟨v,hv,ne⟩ := left
    exact Fintype.card_subtype_lt (x := v) (by simp [ne,cutSide,hv])
omit [Fintype V] in
private theorem otherIn (s : Finset V) (h : V) (sz : 2 ≤ s.card) : ∃ v ∈ s, v ≠ h := by
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp sz
  by_cases eq : x = h
  · exact ⟨y,hy,fun e => xy (eq.trans e.symm)⟩
  · exact ⟨x,hx,eq⟩
theorem colorable_of_one_cut (m : Multi V) (s : Finset V) (size : m.cutSize s = 1)
    (order : 3 ≤ Fintype.card V) (bound : ∀ v, m.degree v ≤ 5)
    (ih : SmallerColorable.{u} (Fintype.card V)) : m.Colorable := by
  classical
  have one : Fintype.card (Copies m s) = 1 := (cardCopies m s).trans size
  obtain ⟨z,unique⟩ := Fintype.card_eq_one_iff.mp one
  have zl : z.1.val ∈ s := by simpa [cutSide] using z.1.property
  have zr : z.2.1.val ∉ s := by simpa [cutSide] using z.2.1.property
  have ne : z.1.val ≠ z.2.1.val := fun h => zr (h ▸ zl)
  by_cases l : 2 ≤ s.card
  · apply ofHub m (cutSide s) z.1.val _ _ bound ih
    · exact hubOfTouch m s _ (fun w => Or.inl (congrArg (fun i : Copies m s => i.1.val) (unique w)))
    · exact splitWingOrders s _ (otherIn _ _ l) ⟨_,zr,ne.symm⟩
  · have r : 2 ≤ sᶜ.card := by have := card_add_card_compl s; omega
    obtain ⟨w,hw,wn⟩ := otherIn sᶜ z.2.1.val r
    apply ofHub m (cutSide s) z.2.1.val _ _ bound ih
    · exact hubOfTouch m s _ (fun w => Or.inr (congrArg (fun i : Copies m s => i.2.1.val) (unique w)))
    · exact splitWingOrders s _ ⟨_,zl,ne⟩ ⟨_,mem_compl.mp hw,wn⟩
private theorem cutComplement (m : Multi V) (s : Finset V) : m.cutSize sᶜ = m.cutSize s := by
  simp only [cutSize,compl_compl]
  rw [sum_comm]
  exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => m.symm _ _))
private theorem cutSingleton (m : Multi V) (x : V) : m.cutSize {x} = m.degree x := by
  have h := sum_add_sum_compl ({x} : Finset V) (m.count x)
  simpa [cutSize,degree,m.loopless] using h
theorem regular_small_cut_orders (m : Multi V) (reg : ∀ x, m.degree x = 5) (s : Finset V)
    (pos : 0 < m.cutSize s) (small : m.cutSize s < 5) : 2 ≤ s.card ∧ 2 ≤ sᶜ.card := by
  have side (t : Finset V) (hp : 0 < m.cutSize t) (hs : m.cutSize t < 5) : 2 ≤ t.card := by
    by_contra! wrong
    rcases Nat.eq_zero_or_pos t.card with hz | hn
    · rw [card_eq_zero.mp hz] at hp
      simp [cutSize] at hp
    · obtain ⟨x,rfl⟩ := card_eq_one.mp (show t.card = 1 by omega)
      rw [cutSingleton,reg] at hs
      omega
  exact ⟨side s pos small,side sᶜ (by rwa [cutComplement]) (by rwa [cutComplement])⟩
theorem colorable_of_regular_unmatched (m : Multi V) (reg : ∀ x, m.degree x = 5)
    (unmatched : ¬ ∃ M : m.support.Subgraph, M.IsPerfectMatching)
    (ih : SmallerColorable.{u} (Fintype.card V)) : m.Colorable := by
  obtain ⟨_,cuts,hcard,_,props⟩ := threeSmallOddCuts m reg unmatched
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < cuts.card by omega)
  have size := (props s hs).2.2.1
  obtain ⟨hl,hr⟩ := regular_small_cut_orders m reg s (by omega) (by omega)
  exact colorable_of_small_cut m s size hl hr (fun v => (reg v).le) ih
end MultFive.Multi
end
section -- MultiMinimal
namespace MultFive
open Finset SimpleGraph
namespace Multi
abbrev cutCount {V : Type*} [Fintype V] [DecidableEq V] (m : Multi V) (s : Finset V) : ℕ :=
  m.cutSize s
def Le {V : Type*} (m₁ m₂ : Multi V) : Prop :=
  ∀ x y, m₁.count x y ≤ m₂.count x y
def comap {V W : Type*} (m : Multi W) (e : V ≃ W) : Multi V where
  count x y := m.count (e x) (e y)
  symm x y := m.symm (e x) (e y)
  loopless x := m.loopless (e x)
abbrev HasPerfectMatching {V : Type*} (m : Multi V) : Prop :=
  ∃ M : m.support.Subgraph, M.IsPerfectMatching
def HasCutHub {V : Type*} [Fintype V] [DecidableEq V] (m : Multi V) (s : Finset V) : Prop :=
  (∃ h ∈ s, ∀ x ∈ s, ∀ y ∈ sᶜ, 0 < m.count x y → x = h) ∨
  (∃ h ∈ sᶜ, ∀ x ∈ s, ∀ y ∈ sᶜ, 0 < m.count x y → y = h)
section BasicCut
variable {V : Type*} [Fintype V] [DecidableEq V] (m : Multi V)
lemma cutCount_compl (s : Finset V) : m.cutCount sᶜ = m.cutCount s := by
  unfold cutCount cutSize
  rw [compl_compl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  exact m.symm y x
@[simp]
lemma cutCount_empty : m.cutCount ∅ = 0 := by
  simp [cutCount, cutSize]
@[simp]
lemma cutCount_univ : m.cutCount Finset.univ = 0 := by
  simp [cutCount, cutSize]
lemma cutCount_singleton (v : V) : m.cutCount {v} = m.degree v := by
  unfold cutCount cutSize degree
  rw [Finset.sum_singleton]
  have hsplit :
      (∑ w : V, m.count v w) =
        (∑ w ∈ ({v} : Finset V), m.count v w) + (∑ w ∈ ({v} : Finset V)ᶜ, m.count v w) := by
    rw [Finset.sum_add_sum_compl]
  rw [hsplit, Finset.sum_singleton, m.loopless v, zero_add]
lemma cutCount_compl_singleton (v : V) : m.cutCount ({v}ᶜ : Finset V) = m.degree v := by
  rw [cutCount_compl, cutCount_singleton]
lemma cutCount_eq_zero_iff (s : Finset V) :
    m.cutCount s = 0 ↔ ∀ x ∈ s, ∀ y ∈ sᶜ, m.count x y = 0 := by
  simp [cutCount, cutSize, Finset.sum_eq_zero_iff]
lemma hasCutHub_compl (s : Finset V) : m.HasCutHub sᶜ ↔ m.HasCutHub s := by
  unfold HasCutHub
  rw [compl_compl]
  constructor
  · rintro (⟨h, hh, hprop⟩ | ⟨h, hh, hprop⟩)
    · refine Or.inr ⟨h, hh, fun x hx y hy hpos => ?_⟩
      exact hprop y hy x hx (by rwa [m.symm y x])
    · refine Or.inl ⟨h, hh, fun x hx y hy hpos => ?_⟩
      exact hprop y hy x hx (by rwa [m.symm y x])
  · rintro (⟨h, hh, hprop⟩ | ⟨h, hh, hprop⟩)
    · refine Or.inr ⟨h, hh, fun x hx y hy hpos => ?_⟩
      exact hprop y hy x hx (by rwa [m.symm y x])
    · refine Or.inl ⟨h, hh, fun x hx y hy hpos => ?_⟩
      exact hprop y hy x hx (by rwa [m.symm y x])
end BasicCut
lemma degree_induce_le {V : Type*} [Fintype V] (m : Multi V) (s : Set V) [Fintype s] (x : s) :
    (m.induce s).degree x ≤ m.degree x.val := by
  classical
  unfold degree induce
  have h1 :
      (∑ w : s, m.count x.val w.val) =
        ∑ w ∈ Finset.univ.filter (fun v : V => v ∈ s), m.count x.val w := by
    refine Finset.sum_nbij' (fun w : s => w.val) (fun w : V => if hw : w ∈ s then ⟨w, hw⟩ else x)
      ?_ ?_ ?_ ?_ ?_
    · intro w _
      simp [w.property]
    · intro w _
      simp
    · intro w _
      simp
    · intro w hw
      have hws : w ∈ s := (Finset.mem_filter.mp hw).2
      simp [hws]
    · intro w _
      rfl
  rw [h1]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
section Monotonicity
private def takeColors (S : Finset (Fin 7)) (k : ℕ) : Finset (Fin 7) :=
  ((S.sort (· ≤ ·)).take k).toFinset
private lemma takeColors_subset (S : Finset (Fin 7)) (k : ℕ) : takeColors S k ⊆ S := by
  intro c hc
  unfold takeColors at hc
  rw [List.mem_toFinset] at hc
  have hmem : c ∈ S.sort (· ≤ ·) := List.mem_of_mem_take hc
  exact (Finset.mem_sort (· ≤ ·)).mp hmem
private lemma takeColors_card (S : Finset (Fin 7)) (k : ℕ) (hk : k ≤ S.card) :
    (takeColors S k).card = k := by
  unfold takeColors
  have hnodup : ((S.sort (· ≤ ·)).take k).Nodup := (S.sort_nodup (· ≤ ·)).take
  rw [List.toFinset_card_of_nodup hnodup, List.length_take, S.length_sort]
  exact Nat.min_eq_left hk
lemma Valid.of_le {V : Type*} {m₁ m₂ : Multi V} {vc ec}
    (hle : m₁.Le m₂) (h : m₂.Valid vc ec) :
    m₁.Valid vc (fun x y => takeColors (ec x y) (m₁.count x y)) where
  symmetric x y := by
    rw [h.symmetric x y, m₁.symm x y]
  size x y := by
    refine takeColors_card (ec x y) (m₁.count x y) ?_
    rw [h.size x y]
    exact hle x y
  vertices x y hpos := by
    exact h.vertices x y (lt_of_lt_of_le hpos (hle x y))
  avoids x y hmem := by
    exact h.avoids x y (takeColors_subset _ _ hmem)
  disjoint x y z hyz := by
    exact (h.disjoint x y z hyz).mono (takeColors_subset _ _) (takeColors_subset _ _)
lemma Colorable.of_le {V : Type*} {m₁ m₂ : Multi V}
    (hle : m₁.Le m₂) (h : m₂.Colorable) : m₁.Colorable := by
  obtain ⟨vc, ec, hv⟩ := h
  exact ⟨vc, _, hv.of_le hle⟩
lemma le_addEdge {V : Type*} [DecidableEq V] (m : Multi V) (a b : V) (hne : a ≠ b) :
    m.Le (m.addEdge a b hne) := by
  intro x y
  simp [addEdge]
lemma Colorable.of_addEdge {V : Type*} [DecidableEq V] {m : Multi V} {a b : V} {hne : a ≠ b}
    (h : (m.addEdge a b hne).Colorable) : m.Colorable :=
  h.of_le (m.le_addEdge a b hne)
lemma degree_addEdge_left {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (a b : V) (hne : a ≠ b) :
    (m.addEdge a b hne).degree a = m.degree a + 1 := by
  unfold degree addEdge
  rw [Finset.sum_add_distrib]
  have h1 : (∑ w : V, if (a = a ∧ w = b) ∨ (a = b ∧ w = a) then 1 else 0) = 1 := by
    have heq :
        (fun w : V => if (a = a ∧ w = b) ∨ (a = b ∧ w = a) then (1 : ℕ) else 0) =
          fun w : V => if w = b then 1 else 0 := by
      funext w
      by_cases hwb : w = b <;> simp [hwb, hne]
    rw [heq]
    simp
  rw [h1]
lemma degree_addEdge_right {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (a b : V) (hne : a ≠ b) :
    (m.addEdge a b hne).degree b = m.degree b + 1 := by
  unfold degree addEdge
  rw [Finset.sum_add_distrib]
  have h1 : (∑ w : V, if (b = a ∧ w = b) ∨ (b = b ∧ w = a) then 1 else 0) = 1 := by
    have heq :
        (fun w : V => if (b = a ∧ w = b) ∨ (b = b ∧ w = a) then (1 : ℕ) else 0) =
          fun w : V => if w = a then 1 else 0 := by
      funext w
      by_cases hwa : w = a <;> simp [hwa, hne.symm]
    rw [heq]
    simp
  rw [h1]
lemma degree_addEdge_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (a b v : V) (hne : a ≠ b) (hva : v ≠ a) (hvb : v ≠ b) :
    (m.addEdge a b hne).degree v = m.degree v := by
  unfold degree addEdge
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [hva, hvb]
lemma sum_degree_addEdge {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (a b : V) (hne : a ≠ b) :
    (∑ v : V, (m.addEdge a b hne).degree v) = (∑ v : V, m.degree v) + 2 := by
  have hfun :
      (fun v : V => (m.addEdge a b hne).degree v) =
        fun v : V => m.degree v + (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
    funext v
    by_cases hva : v = a
    · subst hva
      simp [degree_addEdge_left, hne]
    · by_cases hvb : v = b
      · subst hvb
        simp [degree_addEdge_right, hne.symm]
      · simp [degree_addEdge_of_ne m a b v hne hva hvb, hva, hvb]
  rw [hfun, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp [add_assoc]
end Monotonicity
section Comap
lemma degree_comap {V W : Type*} [Fintype V] [Fintype W]
    (m : Multi W) (e : V ≃ W) (v : V) :
    (m.comap e).degree v = m.degree (e v) := by
  unfold degree comap
  exact Equiv.sum_comp e (fun w => m.count (e v) w)
lemma Valid.comap {V W : Type*} {m : Multi W} {vc ec}
    (h : m.Valid vc ec) (e : V ≃ W) :
    (m.comap e).Valid (fun x => vc (e x)) (fun x y => ec (e x) (e y)) where
  symmetric x y := h.symmetric (e x) (e y)
  size x y := h.size (e x) (e y)
  vertices x y hpos := h.vertices (e x) (e y) hpos
  avoids x y := h.avoids (e x) (e y)
  disjoint x y z hyz := h.disjoint (e x) (e y) (e z) (fun heq => hyz (e.injective heq))
lemma colorable_comap_iff {V W : Type*} (m : Multi W) (e : V ≃ W) :
    (m.comap e).Colorable ↔ m.Colorable := by
  constructor
  · rintro ⟨vc, ec, hv⟩
    refine ⟨fun x => vc (e.symm x), fun x y => ec (e.symm x) (e.symm y), ?_, ?_, ?_, ?_, ?_⟩
    · intro x y; exact hv.symmetric (e.symm x) (e.symm y)
    · intro x y; simpa [comap] using hv.size (e.symm x) (e.symm y)
    · intro x y hpos; exact hv.vertices (e.symm x) (e.symm y) (by simpa [comap] using hpos)
    · intro x y; exact hv.avoids (e.symm x) (e.symm y)
    · intro x y z hyz
      exact hv.disjoint (e.symm x) (e.symm y) (e.symm z) (fun heq => hyz (e.symm.injective heq))
  · rintro ⟨vc, ec, hv⟩
    exact ⟨_, _, hv.comap e⟩
end Comap
theorem colorable_of_cutCount_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (s : Finset V) (hcut : m.cutCount s = 0)
    (hs1 : (m.induce (s : Set V)).Colorable)
    (hs2 : (m.induce ((sᶜ : Finset V) : Set V)).Colorable) : m.Colorable := by
  have hzero : ∀ x ∈ s, ∀ y ∈ sᶜ, m.count x y = 0 := (m.cutCount_eq_zero_iff s).mp hcut
  obtain ⟨vc₁, ec₁, h₁⟩ := hs1
  obtain ⟨vc₂, ec₂, h₂⟩ := hs2
  refine ⟨fun x => if hx : x ∈ s then vc₁ ⟨x, hx⟩ else vc₂ ⟨x, Finset.mem_compl.mpr hx⟩,
    fun x y =>
      if hx : x ∈ s then
        if hy : y ∈ s then ec₁ ⟨x, hx⟩ ⟨y, hy⟩ else ∅
      else
        if hy : y ∈ s then ∅ else ec₂ ⟨x, Finset.mem_compl.mpr hx⟩ ⟨y, Finset.mem_compl.mpr hy⟩,
    ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [hx, hy, h₁.symmetric, h₂.symmetric]
  · intro x y
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · simp [hx, hy, h₁.size, induce]
    · simp only [hx, hy, ↓reduceDIte, Finset.card_empty]
      exact (hzero x hx y (Finset.mem_compl.mpr hy)).symm
    · simp only [hx, hy, ↓reduceDIte, Finset.card_empty]
      rw [m.symm x y]
      exact (hzero y hy x (Finset.mem_compl.mpr hx)).symm
    · simp [hx, hy, h₂.size, induce]
  · intro x y hpos
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · simp only [hx, hy, ↓reduceDIte]
      exact h₁.vertices ⟨x, hx⟩ ⟨y, hy⟩ hpos
    · exfalso
      have := hzero x hx y (Finset.mem_compl.mpr hy)
      omega
    · exfalso
      rw [m.symm x y] at hpos
      have := hzero y hy x (Finset.mem_compl.mpr hx)
      omega
    · simp only [hx, hy, ↓reduceDIte]
      exact h₂.vertices ⟨x, Finset.mem_compl.mpr hx⟩ ⟨y, Finset.mem_compl.mpr hy⟩ hpos
  · intro x y
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [hx, hy, h₁.avoids, h₂.avoids]
  · intro x y z hyz
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> by_cases hz : z ∈ s <;>
      simp only [hx, hy, hz, ↓reduceDIte, Finset.disjoint_empty_left, Finset.disjoint_empty_right]
    · exact h₁.disjoint ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ (fun heq => hyz (congrArg Subtype.val heq))
    · exact h₂.disjoint ⟨x, Finset.mem_compl.mpr hx⟩ ⟨y, Finset.mem_compl.mpr hy⟩
        ⟨z, Finset.mem_compl.mpr hz⟩ (fun heq => hyz (congrArg Subtype.val heq))
private lemma extend_deg_zero {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (s : V)
    {vc' : (({s}ᶜ : Finset V) : Set V) → Fin 7}
    {ec' : (({s}ᶜ : Finset V) : Set V) → (({s}ᶜ : Finset V) : Set V) → Finset (Fin 7)}
    (hv' : (m.induce (({s}ᶜ : Finset V) : Set V)).Valid vc' ec')
    (hzero : ∀ w, m.count s w = 0) : m.Colorable := by
  have hmemS : ∀ {w : V}, w ≠ s → w ∈ (({s}ᶜ : Finset V) : Set V) := fun hw => by simp [hw]
  refine ⟨fun x => if hx : x = s then 0 else vc' ⟨x, hmemS hx⟩,
    fun x y => if hx : x = s then ∅ else if hy : y = s then ∅ else ec' ⟨x, hmemS hx⟩ ⟨y, hmemS hy⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases hx : x = s <;> by_cases hy : y = s <;> simp [hx, hy, hv'.symmetric]
  · intro x y
    by_cases hx : x = s <;> by_cases hy : y = s
    · simp [hx, hy, m.loopless]
    · simp [hx, hzero]
    · simp [hx, hy, m.symm x s, hzero]
    · simp [hx, hy, hv'.size, induce]
  · intro x y hpos
    by_cases hx : x = s
    · subst x; simp [hzero] at hpos
    · by_cases hy : y = s
      · subst y; rw [m.symm x s] at hpos; simp [hzero] at hpos
      · simp only [hx, hy, ↓reduceDIte]
        exact hv'.vertices ⟨x, hmemS hx⟩ ⟨y, hmemS hy⟩ hpos
  · intro x y
    by_cases hx : x = s <;> by_cases hy : y = s <;> simp [hx, hy, hv'.avoids]
  · intro x y z hyz
    by_cases hx : x = s <;> by_cases hy : y = s <;> by_cases hz : z = s <;>
      simp [hx, hy, hz]
    exact hv'.disjoint ⟨x, hmemS hx⟩ ⟨y, hmemS hy⟩ ⟨z, hmemS hz⟩
      (fun heq => hyz (congrArg Subtype.val heq))
private lemma extend_deg_one_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (s w : V) (hw : w ≠ s)
    {vc' : (({s}ᶜ : Finset V) : Set V) → Fin 7}
    {ec' : (({s}ᶜ : Finset V) : Set V) → (({s}ᶜ : Finset V) : Set V) → Finset (Fin 7)}
    (hv' : (m.induce (({s}ᶜ : Finset V) : Set V)).Valid vc' ec')
    (hother : ∀ u, u ≠ w → m.count s u = 0)
    (E : Finset (Fin 7)) (hE_card : E.card = m.count s w)
    (hE_vc : vc' ⟨w, by simp [hw]⟩ ∉ E)
    (hE_ec : ∀ u : (({s}ᶜ : Finset V) : Set V), Disjoint E (ec' ⟨w, by simp [hw]⟩ u))
    (cs : Fin 7) (hcs_vc : cs ≠ vc' ⟨w, by simp [hw]⟩) (hcs_E : cs ∉ E) :
    m.Colorable := by
  have hmemS : ∀ {u : V}, u ≠ s → u ∈ (({s}ᶜ : Finset V) : Set V) := fun hu => by simp [hu]
  let vc : V → Fin 7 := fun x => if hx : x = s then cs else vc' ⟨x, hmemS hx⟩
  let ec : V → V → Finset (Fin 7) := fun x y =>
    if (x = s ∧ y = w) ∨ (x = w ∧ y = s) then E
    else if hx : x = s then ∅
    else if hy : y = s then ∅
    else ec' ⟨x, hmemS hx⟩ ⟨y, hmemS hy⟩
  refine ⟨vc, ec, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp only [ec]
    by_cases h1 : (x = s ∧ y = w) ∨ (x = w ∧ y = s)
    · have h2 : (y = s ∧ x = w) ∨ (y = w ∧ x = s) := by tauto
      simp [h1, h2]
    · have h2 : ¬ ((y = s ∧ x = w) ∨ (y = w ∧ x = s)) := by tauto
      simp only [h1, h2, ↓reduceIte]
      by_cases hx : x = s <;> by_cases hy : y = s <;> simp [hx, hy, hv'.symmetric]
  · intro x y
    dsimp only [ec]
    by_cases h1 : (x = s ∧ y = w) ∨ (x = w ∧ y = s)
    · simp only [h1, ↓reduceIte]
      rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]; exact hE_card
      · rw [hx, hy, m.symm w s]; exact hE_card
    · simp only [h1, ↓reduceIte]
      by_cases hx : x = s
      · subst x
        have hyw : y ≠ w := fun hyw => h1 (Or.inl ⟨rfl, hyw⟩)
        simp [hother y hyw]
      · by_cases hy : y = s
        · subst y
          have hxw : x ≠ w := fun hxw => h1 (Or.inr ⟨hxw, rfl⟩)
          simp [hx, m.symm x s, hother x hxw]
        · simp [hx, hy, hv'.size, induce]
  · intro x y hpos
    dsimp only [vc]
    by_cases hx : x = s
    · subst x
      have hyw : y = w := by
        by_contra hyw
        have := hother y hyw
        omega
      subst y
      simp [hw, hcs_vc]
    · by_cases hy : y = s
      · subst y
        have hxw : x = w := by
          by_contra hxw
          rw [m.symm x s] at hpos
          have := hother x hxw
          omega
        subst x
        simp [hw, hcs_vc.symm]
      · simp only [hx, hy, ↓reduceDIte]
        exact hv'.vertices ⟨x, hmemS hx⟩ ⟨y, hmemS hy⟩ hpos
  · intro x y
    dsimp only [vc, ec]
    by_cases h1 : (x = s ∧ y = w) ∨ (x = w ∧ y = s)
    · simp only [h1, ↓reduceIte]
      rcases h1 with ⟨hx, _⟩ | ⟨hx, _⟩
      · rw [hx]; simp [hcs_E]
      · rw [hx]; simp [hw, hE_vc]
    · simp only [h1, ↓reduceIte]
      by_cases hx : x = s <;> by_cases hy : y = s <;> simp [hx, hy, hv'.avoids]
  · intro x y z hyz
    dsimp only [ec]
    by_cases hx : x = s
    · subst x
      by_cases hyw : y = w
      · subst y
        have hzw : z ≠ w := hyz.symm
        simp [hw.symm, hzw]
      · by_cases hzw : z = w
        · subst z
          simp [hw.symm, hyw]
        · simp [hw.symm, hyw, hzw]
    · by_cases hxw : x = w
      · subst x
        by_cases hys : y = s
        · subst y
          have hzs : z ≠ s := hyz.symm
          have h1 : (w = s ∧ s = w) ∨ (w = w ∧ s = s) := Or.inr ⟨rfl, rfl⟩
          have h2 : ¬ ((w = s ∧ z = w) ∨ (w = w ∧ z = s)) := by
            rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw h; exact hzs h
          rw [if_pos h1, if_neg h2, dif_neg hw, dif_neg hzs]
          exact hE_ec ⟨z, hmemS hzs⟩
        · by_cases hzs : z = s
          · subst z
            have h1 : ¬ ((w = s ∧ y = w) ∨ (w = w ∧ y = s)) := by
              rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw h; exact hys h
            have h2 : (w = s ∧ s = w) ∨ (w = w ∧ s = s) := Or.inr ⟨rfl, rfl⟩
            rw [if_neg h1, dif_neg hw, dif_neg hys, if_pos h2]
            exact (hE_ec ⟨y, hmemS hys⟩).symm
          · have h1 : ¬ ((w = s ∧ y = w) ∨ (w = w ∧ y = s)) := by
              rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw h; exact hys h
            have h2 : ¬ ((w = s ∧ z = w) ∨ (w = w ∧ z = s)) := by
              rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw h; exact hzs h
            rw [if_neg h1, dif_neg hw, dif_neg hys, if_neg h2, dif_neg hw, dif_neg hzs]
            exact hv'.disjoint ⟨w, hmemS hw⟩ ⟨y, hmemS hys⟩ ⟨z, hmemS hzs⟩
              (fun heq => hyz (congrArg Subtype.val heq))
      · by_cases hys : y = s <;> by_cases hzs : z = s <;> simp [hx, hxw, hys, hzs]
        exact hv'.disjoint ⟨x, hmemS hx⟩ ⟨y, hmemS hys⟩ ⟨z, hmemS hzs⟩
          (fun heq => hyz (congrArg Subtype.val heq))
private lemma extend_deg_two_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (s w₁ w₂ : V) (hw12 : w₁ ≠ w₂) (hw₁ : w₁ ≠ s) (hw₂ : w₂ ≠ s)
    {vc' : (({s}ᶜ : Finset V) : Set V) → Fin 7}
    {ec' : (({s}ᶜ : Finset V) : Set V) → (({s}ᶜ : Finset V) : Set V) → Finset (Fin 7)}
    (hv' : (m.induce (({s}ᶜ : Finset V) : Set V)).Valid vc' ec')
    (hcnt₁ : m.count s w₁ = 1) (hcnt₂ : m.count s w₂ = 1)
    (hother : ∀ u, u ≠ w₁ → u ≠ w₂ → m.count s u = 0)
    (c₁ c₂ cs : Fin 7) (hc₂_ne_c₁ : c₂ ≠ c₁)
    (hc₁_vc : c₁ ≠ vc' ⟨w₁, by simp [hw₁]⟩)
    (hc₁_ec : ∀ u : (({s}ᶜ : Finset V) : Set V), c₁ ∉ ec' ⟨w₁, by simp [hw₁]⟩ u)
    (hc₂_vc : c₂ ≠ vc' ⟨w₂, by simp [hw₂]⟩)
    (hc₂_ec : ∀ u : (({s}ᶜ : Finset V) : Set V), c₂ ∉ ec' ⟨w₂, by simp [hw₂]⟩ u)
    (hcs_ne1 : cs ≠ vc' ⟨w₁, by simp [hw₁]⟩) (hcs_ne2 : cs ≠ vc' ⟨w₂, by simp [hw₂]⟩)
    (hcs_nec1 : cs ≠ c₁) (hcs_nec2 : cs ≠ c₂) :
    m.Colorable := by
  have hmemS : ∀ {u : V}, u ≠ s → u ∈ (({s}ᶜ : Finset V) : Set V) := fun hu => by simp [hu]
  let vc : V → Fin 7 := fun x => if hx : x = s then cs else vc' ⟨x, hmemS hx⟩
  let ec : V → V → Finset (Fin 7) := fun x y =>
    if (x = s ∧ y = w₁) ∨ (x = w₁ ∧ y = s) then {c₁}
    else if (x = s ∧ y = w₂) ∨ (x = w₂ ∧ y = s) then {c₂}
    else if hx : x = s then ∅
    else if hy : y = s then ∅
    else ec' ⟨x, hmemS hx⟩ ⟨y, hmemS hy⟩
  refine ⟨vc, ec, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp only [ec]
    by_cases h1 : (x = s ∧ y = w₁) ∨ (x = w₁ ∧ y = s)
    · have h1' : (y = s ∧ x = w₁) ∨ (y = w₁ ∧ x = s) := by tauto
      rw [if_pos h1, if_pos h1']
    · have h1' : ¬ ((y = s ∧ x = w₁) ∨ (y = w₁ ∧ x = s)) := by tauto
      rw [if_neg h1, if_neg h1']
      by_cases h2 : (x = s ∧ y = w₂) ∨ (x = w₂ ∧ y = s)
      · have h2' : (y = s ∧ x = w₂) ∨ (y = w₂ ∧ x = s) := by tauto
        rw [if_pos h2, if_pos h2']
      · have h2' : ¬ ((y = s ∧ x = w₂) ∨ (y = w₂ ∧ x = s)) := by tauto
        rw [if_neg h2, if_neg h2']
        by_cases hx : x = s <;> by_cases hy : y = s <;> simp [hx, hy, hv'.symmetric]
  · intro x y
    dsimp only [ec]
    by_cases h1 : (x = s ∧ y = w₁) ∨ (x = w₁ ∧ y = s)
    · rw [if_pos h1, Finset.card_singleton]
      rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]; exact hcnt₁.symm
      · rw [hx, hy, m.symm w₁ s]; exact hcnt₁.symm
    · rw [if_neg h1]
      by_cases h2 : (x = s ∧ y = w₂) ∨ (x = w₂ ∧ y = s)
      · rw [if_pos h2, Finset.card_singleton]
        rcases h2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]; exact hcnt₂.symm
        · rw [hx, hy, m.symm w₂ s]; exact hcnt₂.symm
      · rw [if_neg h2]
        by_cases hx : x = s
        · subst x
          have hy1 : y ≠ w₁ := fun h => h1 (Or.inl ⟨rfl, h⟩)
          have hy2 : y ≠ w₂ := fun h => h2 (Or.inl ⟨rfl, h⟩)
          simp [hother y hy1 hy2]
        · by_cases hy : y = s
          · subst y
            have hx1 : x ≠ w₁ := fun h => h1 (Or.inr ⟨h, rfl⟩)
            have hx2 : x ≠ w₂ := fun h => h2 (Or.inr ⟨h, rfl⟩)
            simp [hx, m.symm x s, hother x hx1 hx2]
          · simp [hx, hy, hv'.size, induce]
  · intro x y hpos
    dsimp only [vc]
    by_cases hx : x = s
    · subst x
      have hy12 : y = w₁ ∨ y = w₂ := by
        by_contra hnot
        simp only [not_or] at hnot
        have := hother y hnot.1 hnot.2
        omega
      rcases hy12 with hy | hy
      · subst y; simp [hw₁, hcs_ne1]
      · subst y; simp [hw₂, hcs_ne2]
    · by_cases hy : y = s
      · subst y
        have hx12 : x = w₁ ∨ x = w₂ := by
          by_contra hnot
          simp only [not_or] at hnot
          rw [m.symm x s] at hpos
          have := hother x hnot.1 hnot.2
          omega
        rcases hx12 with hx' | hx'
        · subst x; simp [hw₁, hcs_ne1.symm]
        · subst x; simp [hw₂, hcs_ne2.symm]
      · simp only [hx, hy, ↓reduceDIte]
        exact hv'.vertices ⟨x, hmemS hx⟩ ⟨y, hmemS hy⟩ hpos
  · intro x y
    dsimp only [vc, ec]
    by_cases h1 : (x = s ∧ y = w₁) ∨ (x = w₁ ∧ y = s)
    · rw [if_pos h1]
      rcases h1 with ⟨hx, _⟩ | ⟨hx, _⟩
      · rw [hx]; simp [hcs_nec1]
      · rw [hx, dif_neg hw₁, Finset.mem_singleton]
        exact hc₁_vc.symm
    · rw [if_neg h1]
      by_cases h2 : (x = s ∧ y = w₂) ∨ (x = w₂ ∧ y = s)
      · rw [if_pos h2]
        rcases h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · rw [hx]; simp [hcs_nec2]
        · rw [hx, dif_neg hw₂, Finset.mem_singleton]
          exact hc₂_vc.symm
      · rw [if_neg h2]
        by_cases hx : x = s <;> by_cases hy : y = s <;> simp [hx, hy, hv'.avoids]
  · intro x y z hyz
    dsimp only [ec]
    by_cases hx : x = s
    · subst x
      by_cases hy1 : y = w₁
      · subst y
        have hz1 : z ≠ w₁ := hyz.symm
        by_cases hz2 : z = w₂
        · subst z
          simp [hw₁.symm, hw₂.symm, hw12.symm, hc₂_ne_c₁.symm]
        · simp [hw₁.symm, hw₂.symm, hz1, hz2]
      · by_cases hy2 : y = w₂
        · subst y
          have hz2 : z ≠ w₂ := hyz.symm
          by_cases hz1 : z = w₁
          · subst z
            simp [hw₁.symm, hw₂.symm, hw12.symm, hc₂_ne_c₁]
          · simp [hw₁.symm, hw₂.symm, hz1, hz2]
        · simp [hw₁.symm, hw₂.symm, hy1, hy2]
    · by_cases hx1 : x = w₁
      · subst x
        have h1s : (w₁ = s ∧ s = w₁) ∨ (w₁ = w₁ ∧ s = s) := Or.inr ⟨rfl, rfl⟩
        by_cases hys : y = s
        · subst y
          have hzs : z ≠ s := hyz.symm
          have h1z : ¬ ((w₁ = s ∧ z = w₁) ∨ (w₁ = w₁ ∧ z = s)) := by
            rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw₁ h; exact hzs h
          have h2z : ¬ ((w₁ = s ∧ z = w₂) ∨ (w₁ = w₂ ∧ z = s)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw₁ h; exact hw12 h
          rw [if_pos h1s, if_neg h1z, if_neg h2z, dif_neg hw₁, dif_neg hzs,
            Finset.disjoint_singleton_left]
          exact hc₁_ec ⟨z, hmemS hzs⟩
        · by_cases hzs : z = s
          · subst z
            have h1y : ¬ ((w₁ = s ∧ y = w₁) ∨ (w₁ = w₁ ∧ y = s)) := by
              rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw₁ h; exact hys h
            have h2y : ¬ ((w₁ = s ∧ y = w₂) ∨ (w₁ = w₂ ∧ y = s)) := by
              rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw₁ h; exact hw12 h
            rw [if_neg h1y, if_neg h2y, dif_neg hw₁, dif_neg hys, if_pos h1s,
              Finset.disjoint_singleton_right]
            exact hc₁_ec ⟨y, hmemS hys⟩
          · have h1y : ¬ ((w₁ = s ∧ y = w₁) ∨ (w₁ = w₁ ∧ y = s)) := by
              rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw₁ h; exact hys h
            have h2y : ¬ ((w₁ = s ∧ y = w₂) ∨ (w₁ = w₂ ∧ y = s)) := by
              rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw₁ h; exact hw12 h
            have h1z : ¬ ((w₁ = s ∧ z = w₁) ∨ (w₁ = w₁ ∧ z = s)) := by
              rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw₁ h; exact hzs h
            have h2z : ¬ ((w₁ = s ∧ z = w₂) ∨ (w₁ = w₂ ∧ z = s)) := by
              rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw₁ h; exact hw12 h
            rw [if_neg h1y, if_neg h2y, dif_neg hw₁, dif_neg hys,
              if_neg h1z, if_neg h2z, dif_neg hw₁, dif_neg hzs]
            exact hv'.disjoint ⟨w₁, hmemS hw₁⟩ ⟨y, hmemS hys⟩ ⟨z, hmemS hzs⟩
              (fun heq => hyz (congrArg Subtype.val heq))
      · by_cases hx2 : x = w₂
        · subst x
          have h1s : ¬ ((w₂ = s ∧ s = w₁) ∨ (w₂ = w₁ ∧ s = s)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw₂ h; exact hw12.symm h
          have h2s : (w₂ = s ∧ s = w₂) ∨ (w₂ = w₂ ∧ s = s) := Or.inr ⟨rfl, rfl⟩
          by_cases hys : y = s
          · subst y
            have hzs : z ≠ s := hyz.symm
            have h1z : ¬ ((w₂ = s ∧ z = w₁) ∨ (w₂ = w₁ ∧ z = s)) := by
              rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw₂ h; exact hw12.symm h
            have h2z : ¬ ((w₂ = s ∧ z = w₂) ∨ (w₂ = w₂ ∧ z = s)) := by
              rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw₂ h; exact hzs h
            rw [if_neg h1s, if_pos h2s, if_neg h1z, if_neg h2z, dif_neg hw₂, dif_neg hzs,
              Finset.disjoint_singleton_left]
            exact hc₂_ec ⟨z, hmemS hzs⟩
          · by_cases hzs : z = s
            · subst z
              have h1y : ¬ ((w₂ = s ∧ y = w₁) ∨ (w₂ = w₁ ∧ y = s)) := by
                rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw₂ h; exact hw12.symm h
              have h2y : ¬ ((w₂ = s ∧ y = w₂) ∨ (w₂ = w₂ ∧ y = s)) := by
                rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw₂ h; exact hys h
              rw [if_neg h1y, if_neg h2y, dif_neg hw₂, dif_neg hys, if_neg h1s, if_pos h2s,
                Finset.disjoint_singleton_right]
              exact hc₂_ec ⟨y, hmemS hys⟩
            · have h1y : ¬ ((w₂ = s ∧ y = w₁) ∨ (w₂ = w₁ ∧ y = s)) := by
                rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw₂ h; exact hw12.symm h
              have h2y : ¬ ((w₂ = s ∧ y = w₂) ∨ (w₂ = w₂ ∧ y = s)) := by
                rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw₂ h; exact hys h
              have h1z : ¬ ((w₂ = s ∧ z = w₁) ∨ (w₂ = w₁ ∧ z = s)) := by
                rintro (⟨h, _⟩ | ⟨h, _⟩); exact hw₂ h; exact hw12.symm h
              have h2z : ¬ ((w₂ = s ∧ z = w₂) ∨ (w₂ = w₂ ∧ z = s)) := by
                rintro (⟨h, _⟩ | ⟨_, h⟩); exact hw₂ h; exact hzs h
              rw [if_neg h1y, if_neg h2y, dif_neg hw₂, dif_neg hys,
                if_neg h1z, if_neg h2z, dif_neg hw₂, dif_neg hzs]
              exact hv'.disjoint ⟨w₂, hmemS hw₂⟩ ⟨y, hmemS hys⟩ ⟨z, hmemS hzs⟩
                (fun heq => hyz (congrArg Subtype.val heq))
        · by_cases hys : y = s <;> by_cases hzs : z = s <;> simp [hx, hx1, hx2, hys, hzs]
          exact hv'.disjoint ⟨x, hmemS hx⟩ ⟨y, hmemS hys⟩ ⟨z, hmemS hzs⟩
            (fun heq => hyz (congrArg Subtype.val heq))
theorem colorable_of_degree_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (hdeg : ∀ v, m.degree v ≤ 5) (s : V) (hs : m.degree s ≤ 2)
    (hsub : (m.induce (({s}ᶜ : Finset V) : Set V)).Colorable) : m.Colorable := by
  obtain ⟨vc', ec', hv'⟩ := hsub
  let S : Finset V := ({s} : Finset V)ᶜ
  have hmemS : ∀ {w : V}, w ≠ s → w ∈ (S : Set V) := fun hw => by simp [S, hw]
  let used (w : V) (hw : w ≠ s) : Finset (Fin 7) :=
    insert (vc' ⟨w, hmemS hw⟩) (Finset.univ.biUnion fun u : (S : Set V) => ec' ⟨w, hmemS hw⟩ u)
  let free (w : V) (hw : w ≠ s) : Finset (Fin 7) := Finset.univ \ used w hw
  have hused_card : ∀ (w : V) (hw : w ≠ s), (used w hw).card + m.count s w ≤ 6 := by
    intro w hw
    have h1 : (used w hw).card ≤
        1 + (Finset.univ.biUnion fun u : (S : Set V) => ec' ⟨w, hmemS hw⟩ u).card := by
      simpa [used, add_comm] using Finset.card_insert_le (vc' ⟨w, hmemS hw⟩)
        (Finset.univ.biUnion fun u : (S : Set V) => ec' ⟨w, hmemS hw⟩ u)
    have h2 : (Finset.univ.biUnion fun u : (S : Set V) => ec' ⟨w, hmemS hw⟩ u).card ≤
        ∑ u : (S : Set V), (ec' ⟨w, hmemS hw⟩ u).card := Finset.card_biUnion_le
    have h3 : (∑ u : (S : Set V), (ec' ⟨w, hmemS hw⟩ u).card) = ∑ u ∈ S, m.count w u := by
      calc
        (∑ u : (S : Set V), (ec' ⟨w, hmemS hw⟩ u).card)
            = ∑ u : (S : Set V), m.count w u.val := by
              refine Finset.sum_congr rfl fun u _ => ?_
              exact hv'.size ⟨w, hmemS hw⟩ u
        _ = ∑ u ∈ S, m.count w u := by
              refine Finset.sum_nbij' (fun u => u.val)
                (fun u => if hu : u ∈ S then ⟨u, hu⟩ else ⟨w, hmemS hw⟩) ?_ ?_ ?_ ?_ ?_
              · intro u _; exact u.property
              · intro u _; simp
              · intro u _; simp
              · intro u hu; simp [hu]
              · intro u _; rfl
    have h4 : m.count w s + ∑ u ∈ S, m.count w u = m.degree w := by
      unfold degree
      have hsp := Finset.sum_add_sum_compl ({s} : Finset V) (fun u => m.count w u)
      simpa [S] using hsp
    have h5 : m.degree w ≤ 5 := hdeg w
    rw [m.symm s w]
    omega
  have hfree_card : ∀ (w : V) (hw : w ≠ s), 1 + m.count s w ≤ (free w hw).card := by
    intro w hw
    have hu := hused_card w hw
    have hc : (free w hw).card = 7 - (used w hw).card := by
      dsimp only [free]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have hvc_not_free : ∀ (w : V) (hw : w ≠ s) {c : Fin 7}, c ∈ free w hw → c ≠ vc' ⟨w, hmemS hw⟩ := by
    intro w hw c hc heq
    have hnu : c ∉ used w hw := (Finset.mem_sdiff.mp hc).2
    apply hnu
    simp [used, heq]
  have hec_not_free : ∀ (w : V) (hw : w ≠ s) (u : (S : Set V)) {c : Fin 7},
      c ∈ free w hw → c ∉ ec' ⟨w, hmemS hw⟩ u := by
    intro w hw u c hc hmem
    have hnu : c ∉ used w hw := (Finset.mem_sdiff.mp hc).2
    apply hnu
    simp only [used, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr ⟨u, hmem⟩
  let N : Finset V := Finset.univ.filter fun w => 0 < m.count s w
  have hN_ne_s : ∀ w ∈ N, w ≠ s := by
    intro w hw heq
    subst heq
    have : 0 < m.count w w := (Finset.mem_filter.mp hw).2
    simp [m.loopless] at this
  have hsum_N : (∑ w ∈ N, m.count s w) = m.degree s := by
    unfold degree
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : 0 < m.count s w
    · simp [h]
    · have h0 : m.count s w = 0 := Nat.eq_zero_of_not_pos h
      simp [h0]
  have hN_card_le : N.card ≤ 2 := by
    have hle : N.card ≤ ∑ w ∈ N, m.count s w := by
      calc
        N.card = ∑ _w ∈ N, 1 := by simp
        _ ≤ ∑ w ∈ N, m.count s w := by
          refine Finset.sum_le_sum fun w hw => ?_
          exact (Finset.mem_filter.mp hw).2
    omega
  have hcases : N.card = 0 ∨ N.card = 1 ∨ N.card = 2 := by omega
  rcases hcases with hN0 | hN1 | hN2
  · have hzero : ∀ w, m.count s w = 0 := by
      intro w
      by_contra hne
      have hpos : 0 < m.count s w := Nat.pos_of_ne_zero hne
      have hw : w ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      have hposN : 0 < N.card := Finset.card_pos.mpr ⟨w, hw⟩
      omega
    exact extend_deg_zero m s hv' hzero
  · obtain ⟨w, hNw⟩ := Finset.card_eq_one.mp hN1
    have hwN : w ∈ N := by simp [hNw]
    have hw : w ≠ s := hN_ne_s w hwN
    have hother : ∀ u, u ≠ w → m.count s u = 0 := by
      intro u hu
      by_contra hne
      have : u ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
      rw [hNw, Finset.mem_singleton] at this
      exact hu this
    have hcnt_le : m.count s w ≤ 2 := by
      have : m.count s w = m.degree s := by rw [← hsum_N, hNw, Finset.sum_singleton]
      omega
    obtain ⟨E, hE_sub, hE_card⟩ :=
      Finset.exists_subset_card_eq (by have := hfree_card w hw; omega : m.count s w ≤ (free w hw).card)
    have hforb_card : (insert (vc' ⟨w, hmemS hw⟩) E).card < (Finset.univ : Finset (Fin 7)).card := by
      have h1 : (insert (vc' ⟨w, hmemS hw⟩) E).card ≤ E.card + 1 := Finset.card_insert_le _ _
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨cs, _, hcs_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb_card
    refine extend_deg_one_neighbor m s w hw hv' hother E hE_card ?_ ?_ cs
      (fun h => hcs_not (Finset.mem_insert.mpr (Or.inl h)))
      (fun h => hcs_not (Finset.mem_insert.mpr (Or.inr h)))
    · intro hmem; exact hvc_not_free w hw (hE_sub hmem) rfl
    · intro u; rw [Finset.disjoint_left]; intro c hcE; exact hec_not_free w hw u (hE_sub hcE)
  · obtain ⟨w₁, w₂, hw12, hNw⟩ := Finset.card_eq_two.mp hN2
    have hw₁N : w₁ ∈ N := by simp [hNw]
    have hw₂N : w₂ ∈ N := by simp [hNw]
    have hw₁ : w₁ ≠ s := hN_ne_s w₁ hw₁N
    have hw₂ : w₂ ≠ s := hN_ne_s w₂ hw₂N
    have hpos₁ : 0 < m.count s w₁ := (Finset.mem_filter.mp hw₁N).2
    have hpos₂ : 0 < m.count s w₂ := (Finset.mem_filter.mp hw₂N).2
    have hsum12 : m.count s w₁ + m.count s w₂ = m.degree s := by
      rw [← hsum_N, hNw, Finset.sum_pair hw12]
    have hcnt₁ : m.count s w₁ = 1 := by omega
    have hcnt₂ : m.count s w₂ = 1 := by omega
    have hother : ∀ u, u ≠ w₁ → u ≠ w₂ → m.count s u = 0 := by
      intro u hu1 hu2
      by_contra hne
      have : u ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
      rw [hNw, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact hu1 rfl
      · exact hu2 rfl
    have hfree₁_pos : 0 < (free w₁ hw₁).card := by have := hfree_card w₁ hw₁; omega
    obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp hfree₁_pos
    have hfree₂_ge : 2 ≤ (free w₂ hw₂).card := by have := hfree_card w₂ hw₂; omega
    have herase_pos : 0 < ((free w₂ hw₂).erase c₁).card := by
      have := Finset.pred_card_le_card_erase (s := free w₂ hw₂) (a := c₁)
      omega
    obtain ⟨c₂, hc₂_er⟩ := Finset.card_pos.mp herase_pos
    have hc₂_ne_c₁ : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂_er).1
    have hc₂ : c₂ ∈ free w₂ hw₂ := (Finset.mem_erase.mp hc₂_er).2
    let forb : Finset (Fin 7) := {vc' ⟨w₁, hmemS hw₁⟩, vc' ⟨w₂, hmemS hw₂⟩, c₁, c₂}
    have hforb_card : forb.card < (Finset.univ : Finset (Fin 7)).card := by
      have h1 : forb.card ≤ 4 := by
        dsimp only [forb]
        calc
          ({vc' ⟨w₁, hmemS hw₁⟩, vc' ⟨w₂, hmemS hw₂⟩, c₁, c₂} : Finset (Fin 7)).card
              ≤ ({vc' ⟨w₂, hmemS hw₂⟩, c₁, c₂} : Finset (Fin 7)).card + 1 := Finset.card_insert_le _ _
          _ ≤ (({c₁, c₂} : Finset (Fin 7)).card + 1) + 1 := by
              have := Finset.card_insert_le (vc' ⟨w₂, hmemS hw₂⟩) ({c₁, c₂} : Finset (Fin 7))
              omega
          _ ≤ ((({c₂} : Finset (Fin 7)).card + 1) + 1) + 1 := by
              have := Finset.card_insert_le c₁ ({c₂} : Finset (Fin 7))
              omega
          _ = 4 := by simp
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨cs, _, hcs_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb_card
    exact extend_deg_two_neighbors m s w₁ w₂ hw12 hw₁ hw₂ hv' hcnt₁ hcnt₂ hother c₁ c₂ cs
      hc₂_ne_c₁ (hvc_not_free w₁ hw₁ hc₁) (fun u => hec_not_free w₁ hw₁ u hc₁)
      (hvc_not_free w₂ hw₂ hc₂) (fun u => hec_not_free w₂ hw₂ u hc₂)
      (fun h => hcs_not (by simp [forb, h])) (fun h => hcs_not (by simp [forb, h]))
      (fun h => hcs_not (by simp [forb, h])) (fun h => hcs_not (by simp [forb, h]))
theorem colorable_of_at_most_one_deficient {V : Type*} [Fintype V] [DecidableEq V]
    (hstep : ∀ m : Multi V, (∀ v, m.degree v ≤ 5) →
      (∀ a b, m.degree a < 5 → m.degree b < 5 → a = b) → m.Colorable) :
    ∀ m : Multi V, (∀ v, m.degree v ≤ 5) → m.Colorable := by
  intro m hdeg
  suffices hmain : ∀ d : ℕ, ∀ m : Multi V, (∀ v, m.degree v ≤ 5) →
      5 * Fintype.card V - (∑ v : V, m.degree v) = d → m.Colorable by
    exact hmain _ m hdeg rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro m hdeg hd
    by_cases htwo : ∃ a b : V, a ≠ b ∧ m.degree a < 5 ∧ m.degree b < 5
    · obtain ⟨a, b, hab, ha, hb⟩ := htwo
      let m' := m.addEdge a b hab
      have hdeg' : ∀ v, m'.degree v ≤ 5 := by
        intro v
        by_cases hva : v = a
        · subst hva; rw [degree_addEdge_left]; omega
        · by_cases hvb : v = b
          · subst hvb; rw [degree_addEdge_right]; omega
          · rw [degree_addEdge_of_ne m a b v hab hva hvb]; exact hdeg v
      have hsum_le : (∑ v : V, m'.degree v) ≤ 5 * Fintype.card V := by
        calc
          (∑ v : V, m'.degree v) ≤ ∑ _v : V, 5 := Finset.sum_le_sum fun v _ => hdeg' v
          _ = 5 * Fintype.card V := by simp [mul_comm]
      have hsum_eq : (∑ v : V, m'.degree v) = (∑ v : V, m.degree v) + 2 :=
        sum_degree_addEdge m a b hab
      have hlt : 5 * Fintype.card V - (∑ v : V, m'.degree v) < d := by omega
      have hcol' : m'.Colorable := ih _ hlt m' hdeg' rfl
      exact hcol'.of_addEdge
    · refine hstep m hdeg ?_
      intro a b ha hb
      by_contra hab
      exact htwo ⟨a, b, hab, ha, hb⟩
def double {V : Type*} [Fintype V] [DecidableEq V] (m : Multi V) (s : V) : Multi (Bool × V) where
  count p q :=
    if p.1 = q.1 then m.count p.2 q.2
    else if p.2 = s ∧ q.2 = s then 5 - m.degree s else 0
  symm p q := by
    by_cases h : p.1 = q.1
    · rw [if_pos h, if_pos h.symm, m.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
      simp [and_comm]
  loopless p := by simp [m.loopless]
def layerSlice {V : Type*} [Fintype V] [DecidableEq V] (C : Finset (Bool × V)) (b : Bool) :
    Finset V :=
  Finset.univ.filter fun x => (b, x) ∈ C
def SeparatesCopies {V : Type*} (C : Finset (Bool × V)) (s : V) : Prop :=
  ((false, s) ∈ C ∧ (true, s) ∉ C) ∨ ((true, s) ∈ C ∧ (false, s) ∉ C)
instance instDecidableSeparatesCopies {V : Type*} [DecidableEq V] (C : Finset (Bool × V)) (s : V) :
    Decidable (SeparatesCopies C s) := by
  unfold SeparatesCopies
  infer_instance
lemma mem_layerSlice {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset (Bool × V)) (b : Bool) (x : V) :
    x ∈ layerSlice C b ↔ (b, x) ∈ C := by
  simp [layerSlice]
lemma not_separatesCopies_iff {V : Type*} (C : Finset (Bool × V)) (s : V) :
    ¬ SeparatesCopies C s ↔ ((false, s) ∈ C ↔ (true, s) ∈ C) := by
  unfold SeparatesCopies
  tauto
lemma degree_double {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (s : V) (hdeg_s : m.degree s ≤ 5) (hdeg_other : ∀ v, v ≠ s → m.degree v = 5)
    (p : Bool × V) : (m.double s).degree p = 5 := by
  rcases p with ⟨b, v⟩
  unfold degree
  rw [Fintype.sum_prod_type]
  cases b
  · rw [Fintype.sum_bool]
    have hff : (∑ x : V, (m.double s).count (false, v) (false, x)) = m.degree v := by
      simp [double, degree]
    have hft : (∑ x : V, (m.double s).count (false, v) (true, x)) =
        if v = s then 5 - m.degree s else 0 := by
      by_cases hvs : v = s
      · subst hvs
        simp [double]
      · simp [double, hvs]
    rw [hff, hft]
    by_cases hvs : v = s
    · subst hvs; simp; omega
    · simp [hvs, hdeg_other v hvs]
  · rw [Fintype.sum_bool]
    have htt : (∑ x : V, (m.double s).count (true, v) (true, x)) = m.degree v := by
      simp [double, degree]
    have htf : (∑ x : V, (m.double s).count (true, v) (false, x)) =
        if v = s then 5 - m.degree s else 0 := by
      by_cases hvs : v = s
      · subst hvs
        simp [double]
      · simp [double, hvs]
    rw [htt, htf]
    by_cases hvs : v = s
    · subst hvs; simp; omega
    · simp [hvs, hdeg_other v hvs]
lemma colorable_of_double {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (s : V) (h : (m.double s).Colorable) : m.Colorable := by
  obtain ⟨vc, ec, hv⟩ := h
  refine ⟨fun x => vc (false, x), fun x y => ec (false, x) (false, y), ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; exact hv.symmetric (false, x) (false, y)
  · intro x y; simpa [double] using hv.size (false, x) (false, y)
  · intro x y hpos; exact hv.vertices (false, x) (false, y) (by simpa [double] using hpos)
  · intro x y; exact hv.avoids (false, x) (false, y)
  · intro x y z hyz
    exact hv.disjoint (false, x) (false, y) (false, z) (fun heq => hyz (congrArg Prod.snd heq))
lemma cutCount_double {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (s : V) (C : Finset (Bool × V)) :
    (m.double s).cutCount C =
      m.cutCount (layerSlice C false) + m.cutCount (layerSlice C true) +
      (if SeparatesCopies C s then 5 - m.degree s else 0) := by
  classical
  have hsum_cut :
      (m.double s).cutCount C =
        ∑ p : Bool × V, ∑ q : Bool × V,
          if p ∈ C ∧ q ∈ Cᶜ then (m.double s).count p q else 0 := by
    unfold cutCount cutSize
    have hfilt : Finset.univ.filter (fun p => p ∈ C) = C := by ext p; simp
    calc
      (∑ p ∈ C, ∑ q ∈ Cᶜ, (m.double s).count p q)
          = ∑ p ∈ C, ∑ q : Bool × V, if q ∈ Cᶜ then (m.double s).count p q else 0 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_filter]
            congr 1; ext q; simp
      _ = ∑ p : Bool × V, if p ∈ C then
            (∑ q : Bool × V, if q ∈ Cᶜ then (m.double s).count p q else 0) else 0 := by
            rw [← Finset.sum_filter, hfilt]
      _ = ∑ p : Bool × V, ∑ q : Bool × V,
            if p ∈ C ∧ q ∈ Cᶜ then (m.double s).count p q else 0 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : p ∈ C <;> simp [hp]
  have hlayer : ∀ b : Bool,
      (∑ x : V, ∑ y : V, if (b, x) ∈ C ∧ (b, y) ∈ Cᶜ then m.count x y else 0) =
        m.cutCount (layerSlice C b) := by
    intro b
    unfold cutCount cutSize
    calc
      (∑ x : V, ∑ y : V, if (b, x) ∈ C ∧ (b, y) ∈ Cᶜ then m.count x y else 0)
          = ∑ x : V, if x ∈ layerSlice C b then
              (∑ y : V, if y ∈ (layerSlice C b)ᶜ then m.count x y else 0) else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : (b, x) ∈ C
            · simp only [mem_layerSlice, hx, true_and, ↓reduceIte]
              refine Finset.sum_congr rfl fun y _ => ?_
              simp [mem_layerSlice]
            · simp [mem_layerSlice, hx]
      _ = ∑ x ∈ layerSlice C b, ∑ y ∈ (layerSlice C b)ᶜ, m.count x y := by
            rw [← Finset.sum_filter]
            have h1 : Finset.univ.filter (fun x => x ∈ layerSlice C b) = layerSlice C b := by
              ext x; simp
            rw [h1]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_filter]
            congr 1; ext y; simp
  have hcross_ft :
      (∑ x : V, ∑ y : V,
        if (false, x) ∈ C ∧ (true, y) ∈ Cᶜ then
          (if x = s ∧ y = s then 5 - m.degree s else 0) else 0) =
        if (false, s) ∈ C ∧ (true, s) ∉ C then 5 - m.degree s else 0 := by
    have hinner : ∀ x : V,
        (∑ y : V, if (false, x) ∈ C ∧ (true, y) ∈ Cᶜ then
          (if x = s ∧ y = s then 5 - m.degree s else 0) else 0) =
        if x = s ∧ (false, s) ∈ C ∧ (true, s) ∉ C then 5 - m.degree s else 0 := by
      intro x
      by_cases hxs : x = s
      · subst hxs
        have heq :
            (fun y : V => if (false, x) ∈ C ∧ (true, y) ∈ Cᶜ then
              (if x = x ∧ y = x then 5 - m.degree x else 0) else 0) =
            fun y : V => if y = x then
              (if (false, x) ∈ C ∧ (true, x) ∉ C then 5 - m.degree x else 0) else 0 := by
          funext y
          by_cases hyx : y = x
          · subst hyx; by_cases h : (false, y) ∈ C ∧ (true, y) ∉ C <;> simp [h]
          · simp [hyx]
        rw [heq]
        simp
      · simp [hxs]
    simp_rw [hinner]
    have heq :
        (fun x : V => if x = s ∧ (false, s) ∈ C ∧ (true, s) ∉ C then 5 - m.degree s else 0) =
        fun x : V => if x = s then
          (if (false, s) ∈ C ∧ (true, s) ∉ C then 5 - m.degree s else 0) else 0 := by
      funext x
      by_cases hxs : x = s <;> simp [hxs]
    rw [heq]
    simp
  have hcross_tf :
      (∑ x : V, ∑ y : V,
        if (true, x) ∈ C ∧ (false, y) ∈ Cᶜ then
          (if x = s ∧ y = s then 5 - m.degree s else 0) else 0) =
        if (true, s) ∈ C ∧ (false, s) ∉ C then 5 - m.degree s else 0 := by
    have hinner : ∀ x : V,
        (∑ y : V, if (true, x) ∈ C ∧ (false, y) ∈ Cᶜ then
          (if x = s ∧ y = s then 5 - m.degree s else 0) else 0) =
        if x = s ∧ (true, s) ∈ C ∧ (false, s) ∉ C then 5 - m.degree s else 0 := by
      intro x
      by_cases hxs : x = s
      · subst hxs
        have heq :
            (fun y : V => if (true, x) ∈ C ∧ (false, y) ∈ Cᶜ then
              (if x = x ∧ y = x then 5 - m.degree x else 0) else 0) =
            fun y : V => if y = x then
              (if (true, x) ∈ C ∧ (false, x) ∉ C then 5 - m.degree x else 0) else 0 := by
          funext y
          by_cases hyx : y = x
          · subst hyx; by_cases h : (true, y) ∈ C ∧ (false, y) ∉ C <;> simp [h]
          · simp [hyx]
        rw [heq]
        simp
      · simp [hxs]
    simp_rw [hinner]
    have heq :
        (fun x : V => if x = s ∧ (true, s) ∈ C ∧ (false, s) ∉ C then 5 - m.degree s else 0) =
        fun x : V => if x = s then
          (if (true, s) ∈ C ∧ (false, s) ∉ C then 5 - m.degree s else 0) else 0 := by
      funext x
      by_cases hxs : x = s <;> simp [hxs]
    rw [heq]
    simp
  rw [hsum_cut, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  simp only [double, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
  rw [hlayer false, hlayer true, hcross_ft, hcross_tf]
  by_cases h0 : (false, s) ∈ C <;> by_cases h1 : (true, s) ∈ C <;>
    simp [SeparatesCopies, h0, h1] <;> omega
lemma cutCount_double_of_not_separates {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (s : V) (C : Finset (Bool × V)) (hnot : ¬ SeparatesCopies C s) :
    (m.double s).cutCount C =
      m.cutCount (layerSlice C false) + m.cutCount (layerSlice C true) := by
  rw [cutCount_double, if_neg hnot, add_zero]
def HasTutteThreePieces {V : Type*} [Fintype V] [DecidableEq V] (m : Multi V) : Prop :=
  ∃ (U : Finset V) (C : Fin 3 → Finset V),
    (Pairwise fun i j => Disjoint (C i) (C j)) ∧
    (∀ i, Disjoint (C i) U) ∧
    (∀ i, (C i).Nonempty) ∧
    (∀ i, m.cutCount (C i) = 1 ∨ m.cutCount (C i) = 3) ∧
    (∀ i, ∀ x ∈ C i, ∀ y ∉ C i, 0 < m.count x y → y ∈ U)
def HasTutteThreeOddPieces {V : Type*} [Fintype V] [DecidableEq V] (m : Multi V) : Prop :=
  ∃ (U : Finset V) (C : Fin 3 → Finset V),
    (Pairwise fun i j => Disjoint (C i) (C j)) ∧
    (∀ i, Disjoint (C i) U) ∧
    (∀ i, (C i).Nonempty) ∧
    (∀ i, Odd (C i).card) ∧
    (∀ i, m.cutCount (C i) = 1 ∨ m.cutCount (C i) = 3) ∧
    (∀ i, ∀ x ∈ C i, ∀ y ∉ C i, 0 < m.count x y → y ∈ U)
lemma HasTutteThreeOddPieces.toPieces {V : Type*} [Fintype V] [DecidableEq V] {m : Multi V}
    (h : m.HasTutteThreeOddPieces) : m.HasTutteThreePieces := by
  obtain ⟨U, C, hdisj, hU, hne, _, hcut, hext⟩ := h
  exact ⟨U, C, hdisj, hU, hne, hcut, hext⟩
lemma hasTutteThreePieces_of_three {V : Type*} [Fintype V] [DecidableEq V] {m : Multi V}
    (U C₁ C₂ C₃ : Finset V)
    (h12 : Disjoint C₁ C₂) (h13 : Disjoint C₁ C₃) (h23 : Disjoint C₂ C₃)
    (hU1 : Disjoint C₁ U) (hU2 : Disjoint C₂ U) (hU3 : Disjoint C₃ U)
    (hne1 : C₁.Nonempty) (hne2 : C₂.Nonempty) (hne3 : C₃.Nonempty)
    (hcut1 : m.cutCount C₁ = 1 ∨ m.cutCount C₁ = 3)
    (hcut2 : m.cutCount C₂ = 1 ∨ m.cutCount C₂ = 3)
    (hcut3 : m.cutCount C₃ = 1 ∨ m.cutCount C₃ = 3)
    (hext1 : ∀ x ∈ C₁, ∀ y ∉ C₁, 0 < m.count x y → y ∈ U)
    (hext2 : ∀ x ∈ C₂, ∀ y ∉ C₂, 0 < m.count x y → y ∈ U)
    (hext3 : ∀ x ∈ C₃, ∀ y ∉ C₃, 0 < m.count x y → y ∈ U) :
    m.HasTutteThreePieces := by
  refine ⟨U, ![C₁, C₂, C₃], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Disjoint.symm]
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
lemma hasTutteThreePieces_of_finset {V : Type*} [Fintype V] [DecidableEq V] {m : Multi V}
    (U : Finset V) (P : Finset (Finset V)) (hcard : 3 ≤ P.card)
    (hdisj : (P : Set (Finset V)).PairwiseDisjoint id)
    (hU : ∀ C ∈ P, Disjoint C U)
    (hne : ∀ C ∈ P, C.Nonempty)
    (hcut : ∀ C ∈ P, m.cutCount C = 1 ∨ m.cutCount C = 3)
    (hext : ∀ C ∈ P, ∀ x ∈ C, ∀ y ∉ C, 0 < m.count x y → y ∈ U) :
    m.HasTutteThreePieces := by
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin 3 ≃ Q := (Q.equivFinOfCardEq hQcard).symm
  let C : Fin 3 → Finset V := fun i => (e i).val
  have hmem : ∀ i, C i ∈ P := fun i => hQP (e i).property
  refine ⟨U, C, ?_, fun i => hU _ (hmem i), fun i => hne _ (hmem i),
    fun i => hcut _ (hmem i), fun i => hext _ (hmem i)⟩
  intro i j hij
  have hneC : C i ≠ C j := fun heq => hij (e.injective (Subtype.ext heq))
  exact hdisj (hmem i) (hmem j) hneC
lemma at_most_one_separates_copies {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (s : V) (hs_lt : m.degree s < 5)
    (U : Finset (Bool × V)) {ι : Type*} (C : ι → Finset (Bool × V))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hU : ∀ i, Disjoint (C i) U)
    (hext : ∀ i, ∀ x ∈ C i, ∀ y ∉ C i, 0 < (m.double s).count x y → y ∈ U)
    {i j : ι} (hi : SeparatesCopies (C i) s) (hj : SeparatesCopies (C j) s) :
    i = j := by
  by_contra hij
  have hadj01 : 0 < (m.double s).count (false, s) (true, s) := by
    simp [double]; omega
  have hadj10 : 0 < (m.double s).count (true, s) (false, s) := by
    simp [double]; omega
  rcases hi with ⟨h0i, h1ni⟩ | ⟨h1i, h0ni⟩
  · have h1U : (true, s) ∈ U := hext i (false, s) h0i (true, s) h1ni hadj01
    have h1nj : (true, s) ∉ C j := Finset.disjoint_right.mp (hU j) h1U
    have h0nj : (false, s) ∉ C j := Finset.disjoint_left.mp (hdisj hij) h0i
    rcases hj with ⟨h0j, _⟩ | ⟨h1j, _⟩
    · exact h0nj h0j
    · exact h1nj h1j
  · have h0U : (false, s) ∈ U := hext i (true, s) h1i (false, s) h0ni hadj10
    have h0nj : (false, s) ∉ C j := Finset.disjoint_right.mp (hU j) h0U
    have h1nj : (true, s) ∉ C j := Finset.disjoint_left.mp (hdisj hij) h1i
    rcases hj with ⟨h0j, _⟩ | ⟨h1j, _⟩
    · exact h0nj h0j
    · exact h1nj h1j
lemma cutCount_ne_one_of_min_deg_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (s : V) (hs_ge : 3 ≤ m.degree s) (hdeg_other : ∀ v, v ≠ s → m.degree v = 5)
    (hno1 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → m.cutCount S ≠ 1)
    (S : Finset V) : m.cutCount S ≠ 1 := by
  by_cases h0 : S.card = 0
  · rw [Finset.card_eq_zero.mp h0, cutCount_empty]; omega
  · by_cases h1 : S.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      rw [cutCount_singleton]
      by_cases hvs : v = s
      · subst hvs; omega
      · rw [hdeg_other v hvs]; omega
    · by_cases hc0 : Sᶜ.card = 0
      · have hSu : S = Finset.univ := by
          have he : Sᶜ = ∅ := Finset.card_eq_zero.mp hc0
          rw [← compl_compl S, he, Finset.compl_empty]
        rw [hSu, cutCount_univ]; omega
      · by_cases hc1 : Sᶜ.card = 1
        · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
          rw [← cutCount_compl, hv, cutCount_singleton]
          by_cases hvs : v = s
          · subst hvs; omega
          · rw [hdeg_other v hvs]; omega
        · exact hno1 S (by omega) (by omega)
lemma cutCount_eq_three_cases {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (s : V) (hdeg_other : ∀ v, v ≠ s → m.degree v = 5)
    (hno3 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → m.cutCount S ≠ 3)
    {S : Finset V} (h3 : m.cutCount S = 3) :
    (S = {s} ∨ S = ({s} : Finset V)ᶜ) ∧ m.degree s = 3 := by
  by_cases h0 : S.card = 0
  · rw [Finset.card_eq_zero.mp h0, cutCount_empty] at h3; omega
  · by_cases h1 : S.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      rw [cutCount_singleton] at h3
      have hvs : v = s := by
        by_contra hne
        have := hdeg_other v hne
        omega
      subst hvs
      exact ⟨Or.inl rfl, h3⟩
    · by_cases hc0 : Sᶜ.card = 0
      · have hSu : S = Finset.univ := by
          have he : Sᶜ = ∅ := Finset.card_eq_zero.mp hc0
          rw [← compl_compl S, he, Finset.compl_empty]
        rw [hSu, cutCount_univ] at h3; omega
      · by_cases hc1 : Sᶜ.card = 1
        · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
          rw [← cutCount_compl, hv, cutCount_singleton] at h3
          have hvs : v = s := by
            by_contra hne
            have := hdeg_other v hne
            omega
          subst hvs
          have hS : S = ({v} : Finset V)ᶜ := by rw [← hv, compl_compl]
          exact ⟨Or.inr hS, h3⟩
        · exact absurd h3 (hno3 S (by omega) (by omega))
theorem not_hasTutteThreePieces_double {V : Type*} [Fintype V] [DecidableEq V]
    (m : Multi V) (s : V)
    (hdeg_other : ∀ v, v ≠ s → m.degree v = 5)
    (hs_ge : 3 ≤ m.degree s) (hs_lt : m.degree s < 5)
    (hconn : ∀ S : Finset V, m.cutCount S = 0 → S = ∅ ∨ S = Finset.univ)
    (hno1 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → m.cutCount S ≠ 1)
    (hno3 : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → m.cutCount S ≠ 3) :
    ¬ (m.double s).HasTutteThreePieces := by
  rintro ⟨U, C, hdisj, hU, hne, hcut, hext⟩
  have hno1_all : ∀ S : Finset V, m.cutCount S ≠ 1 :=
    cutCount_ne_one_of_min_deg_ge_three m s hs_ge hdeg_other hno1
  have hex_nonsep : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ¬ SeparatesCopies (C i) s ∧ ¬ SeparatesCopies (C j) s := by
    by_cases h0 : SeparatesCopies (C 0) s
    · refine ⟨1, 2, 0, by decide, by decide, by decide, ?_, ?_⟩
      · intro h1
        have := at_most_one_separates_copies m s hs_lt U C hdisj hU hext h0 h1
        exact absurd this (by decide)
      · intro h2
        have := at_most_one_separates_copies m s hs_lt U C hdisj hU hext h0 h2
        exact absurd this (by decide)
    · by_cases h1 : SeparatesCopies (C 1) s
      · refine ⟨0, 2, 1, by decide, by decide, by decide, h0, ?_⟩
        intro h2
        have := at_most_one_separates_copies m s hs_lt U C hdisj hU hext h1 h2
        exact absurd this (by decide)
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1⟩
  obtain ⟨i, j, k, hij, hik, hjk, hns_i, hns_j⟩ := hex_nonsep
  let P₀ : Finset (Bool × V) := Finset.univ.filter fun p => p.1 = false ∧ p.2 ≠ s
  let P₁ : Finset (Bool × V) := Finset.univ.filter fun p => p.1 = true ∧ p.2 ≠ s
  let Q₀ : Finset (Bool × V) := Finset.univ.filter fun p => p.1 = true ∨ p.2 = s
  let Q₁ : Finset (Bool × V) := Finset.univ.filter fun p => p.1 = false ∨ p.2 = s
  have hclassify : ∀ r : Fin 3, ¬ SeparatesCopies (C r) s →
      (C r = P₀ ∨ C r = P₁ ∨ C r = Q₀ ∨ C r = Q₁) ∧ m.degree s = 3 := by
    intro r hns
    have hdecomp := cutCount_double_of_not_separates m s (C r) hns
    have hcr := hcut r
    rw [hdecomp] at hcr
    have ha1 := hno1_all (layerSlice (C r) false)
    have hb1 := hno1_all (layerSlice (C r) true)
    have hpair :
        (m.cutCount (layerSlice (C r) false) = 3 ∧ m.cutCount (layerSlice (C r) true) = 0) ∨
        (m.cutCount (layerSlice (C r) false) = 0 ∧ m.cutCount (layerSlice (C r) true) = 3) := by
      omega
    have hiff : s ∈ layerSlice (C r) false ↔ s ∈ layerSlice (C r) true := by
      simpa [mem_layerSlice] using (not_separatesCopies_iff (C r) s).mp hns
    rcases hpair with ⟨h3, h0⟩ | ⟨h0, h3⟩
    · obtain ⟨hS0, hds⟩ := cutCount_eq_three_cases m s hdeg_other hno3 h3
      have hS1 := hconn (layerSlice (C r) true) h0
      refine ⟨?_, hds⟩
      rcases hS0 with hS0 | hS0
      · -- `layerSlice false = {s}`, so `s ∈ layerSlice true`, forcing `layerSlice true = univ`, hence `C r = Q₀`.
        have hs1 : s ∈ layerSlice (C r) true := hiff.mp (by simp [hS0])
        have hS1u : layerSlice (C r) true = Finset.univ := by
          rcases hS1 with hS1 | hS1
          · simp [hS1] at hs1
          · exact hS1
        refine Or.inr (Or.inr (Or.inl ?_))
        ext ⟨b, x⟩
        cases b
        · simp [Q₀, ← mem_layerSlice, hS0]
        · simp [Q₀, ← mem_layerSlice, hS1u]
      · -- `layerSlice false = {s}ᶜ`, so `s ∉ layerSlice true`, forcing `layerSlice true = ∅`, hence `C r = P₀`.
        have hs1 : s ∉ layerSlice (C r) true := fun h => by
          have := hiff.mpr h
          simp [hS0] at this
        have hS1e : layerSlice (C r) true = ∅ := by
          rcases hS1 with hS1 | hS1
          · exact hS1
          · simp [hS1] at hs1
        refine Or.inl ?_
        ext ⟨b, x⟩
        cases b
        · simp [P₀, ← mem_layerSlice, hS0]
        · simp [P₀, ← mem_layerSlice, hS1e]
    · obtain ⟨hS1, hds⟩ := cutCount_eq_three_cases m s hdeg_other hno3 h3
      have hS0 := hconn (layerSlice (C r) false) h0
      refine ⟨?_, hds⟩
      rcases hS1 with hS1 | hS1
      · -- `layerSlice true = {s}`, forcing `layerSlice false = univ`, hence `C r = Q₁`.
        have hs0 : s ∈ layerSlice (C r) false := hiff.mpr (by simp [hS1])
        have hS0u : layerSlice (C r) false = Finset.univ := by
          rcases hS0 with hS0 | hS0
          · simp [hS0] at hs0
          · exact hS0
        refine Or.inr (Or.inr (Or.inr ?_))
        ext ⟨b, x⟩
        cases b
        · simp [Q₁, ← mem_layerSlice, hS0u]
        · simp [Q₁, ← mem_layerSlice, hS1]
      · -- `layerSlice true = {s}ᶜ`, forcing `layerSlice false = ∅`, hence `C r = P₁`.
        have hs0 : s ∉ layerSlice (C r) false := fun h => by
          have := hiff.mp h
          simp [hS1] at this
        have hS0e : layerSlice (C r) false = ∅ := by
          rcases hS0 with hS0 | hS0
          · exact hS0
          · simp [hS0] at hs0
        refine Or.inr (Or.inl ?_)
        ext ⟨b, x⟩
        cases b
        · simp [P₁, ← mem_layerSlice, hS0e]
        · simp [P₁, ← mem_layerSlice, hS1]
  obtain ⟨hCi, hds⟩ := hclassify i hns_i
  obtain ⟨hCj, _⟩ := hclassify j hns_j
  have hex_v : ∃ v : V, v ≠ s ∧ 0 < m.count v s := by
    have hpos_sum : 0 < ∑ w : V, m.count s w := by rw [← degree]; omega
    obtain ⟨v, _, hvpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos_sum)
    have hvs : v ≠ s := by
      intro heq; subst heq; exact hvpos (m.loopless v)
    exact ⟨v, hvs, by rw [m.symm v s]; exact Nat.pos_of_ne_zero hvpos⟩
  obtain ⟨v, hvs, hv_adj⟩ := hex_v
  obtain ⟨d, hdk⟩ := hne k
  have hdi : d ∉ C i := Finset.disjoint_right.mp (hdisj hik) hdk
  have hdj : d ∉ C j := Finset.disjoint_right.mp (hdisj hjk) hdk
  have hdU : d ∉ U := Finset.disjoint_left.mp (hU k) hdk
  have hdisj_ij : Disjoint (C i) (C j) := hdisj hij
  have h_not_same : ∀ {A : Finset (Bool × V)}, C i = A → C j = A → False := by
    intro A hA1 hA2
    obtain ⟨x, hx⟩ := hne i
    have hxj : x ∈ C j := by rw [hA2, ← hA1]; exact hx
    exact Finset.disjoint_left.mp hdisj_ij hx hxj
  have h_not_P0_Q1 : ∀ {x y : Fin 3}, Disjoint (C x) (C y) → C x = P₀ → C y = Q₁ → False := by
    intro x y hd h1 h2
    have hm1 : (false, v) ∈ C x := by rw [h1]; simp [P₀, hvs]
    have hm2 : (false, v) ∈ C y := by rw [h2]; simp [Q₁]
    exact Finset.disjoint_left.mp hd hm1 hm2
  have h_not_P1_Q0 : ∀ {x y : Fin 3}, Disjoint (C x) (C y) → C x = P₁ → C y = Q₀ → False := by
    intro x y hd h1 h2
    have hm1 : (true, v) ∈ C x := by rw [h1]; simp [P₁, hvs]
    have hm2 : (true, v) ∈ C y := by rw [h2]; simp [Q₀]
    exact Finset.disjoint_left.mp hd hm1 hm2
  have h_not_Q0_Q1 : ∀ {x y : Fin 3}, Disjoint (C x) (C y) → C x = Q₀ → C y = Q₁ → False := by
    intro x y hd h1 h2
    have hm1 : (false, s) ∈ C x := by rw [h1]; simp [Q₀]
    have hm2 : (false, s) ∈ C y := by rw [h2]; simp [Q₁]
    exact Finset.disjoint_left.mp hd hm1 hm2
  have h_not_P0_Q0 : ∀ {A B : Finset (Bool × V)}, (d ∉ A) → (d ∉ B) → A = P₀ → B = Q₀ → False := by
    intro A B hn1 hn2 h1 h2
    subst h1; subst h2
    rcases d with ⟨b, x⟩
    cases b <;> by_cases hxs : x = s <;> simp [P₀, Q₀, hxs] at hn1 hn2
  have h_not_P1_Q1 : ∀ {A B : Finset (Bool × V)}, (d ∉ A) → (d ∉ B) → A = P₁ → B = Q₁ → False := by
    intro A B hn1 hn2 h1 h2
    subst h1; subst h2
    rcases d with ⟨b, x⟩
    cases b <;> by_cases hxs : x = s <;> simp [P₁, Q₁, hxs] at hn1 hn2
  have h_not_P0_P1 : ∀ {x y : Fin 3}, d ∉ C x → d ∉ C y → C x = P₀ → C y = P₁ → False := by
    intro x y hnx hny h1 h2
    have hs0_U : (false, s) ∈ U := by
      refine hext x (false, v) (by rw [h1]; simp [P₀, hvs]) (false, s)
        (by rw [h1]; simp [P₀]) ?_
      simpa [double] using hv_adj
    have hs1_U : (true, s) ∈ U := by
      refine hext y (true, v) (by rw [h2]; simp [P₁, hvs]) (true, s)
        (by rw [h2]; simp [P₁]) ?_
      simpa [double] using hv_adj
    rcases d with ⟨b, z⟩
    cases b
    · by_cases hzs : z = s
      · subst hzs; exact hdU hs0_U
      · exact hnx (by rw [h1]; simp [P₀, hzs])
    · by_cases hzs : z = s
      · subst hzs; exact hdU hs1_U
      · exact hny (by rw [h2]; simp [P₁, hzs])
  rcases hCi with hi0 | hi1 | hi2 | hi3 <;> rcases hCj with hj0 | hj1 | hj2 | hj3
  · exact h_not_same hi0 hj0
  · exact h_not_P0_P1 hdi hdj hi0 hj1
  · exact h_not_P0_Q0 hdi hdj hi0 hj2
  · exact h_not_P0_Q1 hdisj_ij hi0 hj3
  · exact h_not_P0_P1 hdj hdi hj0 hi1
  · exact h_not_same hi1 hj1
  · exact h_not_P1_Q0 hdisj_ij hi1 hj2
  · exact h_not_P1_Q1 hdi hdj hi1 hj3
  · exact h_not_P0_Q0 hdj hdi hj0 hi2
  · exact h_not_P1_Q0 hdisj_ij.symm hj1 hi2
  · exact h_not_same hi2 hj2
  · exact h_not_Q0_Q1 hdisj_ij hi2 hj3
  · exact h_not_P0_Q1 hdisj_ij.symm hj0 hi3
  · exact h_not_P1_Q1 hdj hdi hj1 hi3
  · exact h_not_Q0_Q1 hdisj_ij.symm hj2 hi3
  · exact h_not_same hi3 hj3
end Multi
abbrev SmallerColorable.{u} (n : ℕ) : Prop :=
  Multi.SmallerColorable.{u} n
def IsMinimalCounterexample.{u} {V : Type u} [Fintype V] (m : Multi V) : Prop :=
  (∀ v, m.degree v ≤ 5) ∧ ¬ m.Colorable ∧ SmallerColorable.{u} (Fintype.card V)
namespace IsMinimalCounterexample
lemma induce_colorable.{u} {V : Type u} [Fintype V] {m : Multi V}
    (hmin : IsMinimalCounterexample.{u} m) (s : Set V) [Fintype s]
    (hlt : Fintype.card s < Fintype.card V) : (m.induce s).Colorable := by
  classical
  exact hmin.2.2 (m.induce s) hlt (fun x => le_trans (m.degree_induce_le s x) (hmin.1 x.val))
lemma colorable_of_le_induce.{u} {V : Type u} [Fintype V] {m : Multi V}
    (hmin : IsMinimalCounterexample.{u} m) (s : Set V) [Fintype s]
    (hlt : Fintype.card s < Fintype.card V) {m₁ : Multi s} (hle : m₁.Le (m.induce s)) :
    m₁.Colorable :=
  (hmin.induce_colorable s hlt).of_le hle
lemma connected.{u} {V : Type u} [Fintype V] [DecidableEq V] {m : Multi V}
    (hmin : IsMinimalCounterexample.{u} m) (S : Finset V) (hcut0 : m.cutCount S = 0) :
    S = ∅ ∨ S = Finset.univ := by
  by_contra hnot
  simp only [not_or] at hnot
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hnot.1
  have hScne : Sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro heq
    apply hnot.2
    rw [← compl_compl S, heq, Finset.compl_empty])
  have hcard_set : ∀ (T : Finset V), Fintype.card (T : Set V) = T.card := fun T => by
    simp [Fintype.card_subtype]
  have hS_lt : Fintype.card (S : Set V) < Fintype.card V := by
    rw [hcard_set]
    have hsum : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
    have : 0 < Sᶜ.card := Finset.card_pos.mpr hScne
    omega
  have hSc_lt : Fintype.card ((Sᶜ : Finset V) : Set V) < Fintype.card V := by
    rw [hcard_set]
    have hsum : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
    have : 0 < S.card := Finset.card_pos.mpr hSne
    omega
  exact hmin.2.1 (m.colorable_of_cutCount_eq_zero S hcut0
    (hmin.induce_colorable (S : Set V) hS_lt)
    (hmin.induce_colorable ((Sᶜ : Finset V) : Set V) hSc_lt))
lemma min_degree_ge_three.{u} {V : Type u} [Fintype V] [DecidableEq V] {m : Multi V}
    (hmin : IsMinimalCounterexample.{u} m) (v : V) : 3 ≤ m.degree v := by
  by_contra hlt3
  have hle2 : m.degree v ≤ 2 := by omega
  have hcard_sub : Fintype.card ((({v}ᶜ : Finset V) : Set V)) < Fintype.card V := by
    have hcard_set : Fintype.card ((({v}ᶜ : Finset V) : Set V)) = ({v}ᶜ : Finset V).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp
    rw [hcard_set, Finset.card_compl, Finset.card_singleton]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  exact hmin.2.1 (m.colorable_of_degree_le_two hmin.1 v hle2
    (hmin.induce_colorable ((({v}ᶜ : Finset V) : Set V)) hcard_sub))
lemma exists_at_most_one_deficient.{u} {V : Type u} [Fintype V] [DecidableEq V] {m : Multi V}
    (hmin : IsMinimalCounterexample.{u} m) :
    ∃ m' : Multi V, m.Le m' ∧ IsMinimalCounterexample.{u} m' ∧
      (∀ a b, m'.degree a < 5 → m'.degree b < 5 → a = b) := by
  suffices hmain : ∀ d : ℕ, ∀ m₁ : Multi V, m.Le m₁ → IsMinimalCounterexample.{u} m₁ →
      5 * Fintype.card V - (∑ v : V, m₁.degree v) = d →
      ∃ m' : Multi V, m.Le m' ∧ IsMinimalCounterexample.{u} m' ∧
        (∀ a b, m'.degree a < 5 → m'.degree b < 5 → a = b) by
    exact hmain _ m (fun _ _ => le_rfl) hmin rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro m₁ hle hmin₁ hd
    by_cases htwo : ∃ a b : V, a ≠ b ∧ m₁.degree a < 5 ∧ m₁.degree b < 5
    · obtain ⟨a, b, hab, ha, hb⟩ := htwo
      let m₂ := m₁.addEdge a b hab
      have hle₂ : m.Le m₂ := fun x y => le_trans (hle x y) (m₁.le_addEdge a b hab x y)
      have hdeg₂ : ∀ v, m₂.degree v ≤ 5 := by
        intro v
        by_cases hva : v = a
        · subst hva; rw [Multi.degree_addEdge_left]; omega
        · by_cases hvb : v = b
          · subst hvb; rw [Multi.degree_addEdge_right]; omega
          · rw [Multi.degree_addEdge_of_ne m₁ a b v hab hva hvb]; exact hmin₁.1 v
      have hnc₂ : ¬ m₂.Colorable := fun hcol => hmin₁.2.1 hcol.of_addEdge
      have hmin₂ : IsMinimalCounterexample.{u} m₂ := ⟨hdeg₂, hnc₂, hmin₁.2.2⟩
      have hsum_le : (∑ v : V, m₂.degree v) ≤ 5 * Fintype.card V := by
        calc
          (∑ v : V, m₂.degree v) ≤ ∑ _v : V, 5 := Finset.sum_le_sum fun v _ => hdeg₂ v
          _ = 5 * Fintype.card V := by simp [mul_comm]
      have hsum_eq : (∑ v : V, m₂.degree v) = (∑ v : V, m₁.degree v) + 2 :=
        Multi.sum_degree_addEdge m₁ a b hab
      have hlt : 5 * Fintype.card V - (∑ v : V, m₂.degree v) < d := by omega
      exact ih _ hlt m₂ hle₂ hmin₂ rfl
    · refine ⟨m₁, hle, hmin₁, fun a b ha hb => ?_⟩
      by_contra hab
      exact htwo ⟨a, b, hab, ha, hb⟩
end IsMinimalCounterexample
def RegularMatchingColorable.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (m : Multi V),
    (∀ v, m.degree v = 5) → m.HasPerfectMatching → m.Colorable
def CutOneColorable.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (m : Multi V),
    SmallerColorable.{u} (Fintype.card V) →
    (∀ v, m.degree v ≤ 5) →
    ∀ s : Finset V, 2 ≤ s.card → 2 ≤ sᶜ.card → m.cutCount s = 1 → m.Colorable
def CutThreeHubColorable.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (m : Multi V),
    SmallerColorable.{u} (Fintype.card V) →
    (∀ v, m.degree v ≤ 5) →
    ∀ s : Finset V, 2 ≤ s.card → 2 ≤ sᶜ.card → m.cutCount s = 3 → m.HasCutHub s → m.Colorable
def CutThreeNonHubColorable.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (m : Multi V),
    SmallerColorable.{u} (Fintype.card V) →
    (∀ v, m.degree v ≤ 5) →
    ∀ s : Finset V, 2 ≤ s.card → 2 ≤ sᶜ.card → m.cutCount s = 3 → ¬ m.HasCutHub s → m.Colorable
def CutThreeColorable.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (m : Multi V),
    SmallerColorable.{u} (Fintype.card V) →
    (∀ v, m.degree v ≤ 5) →
    ∀ s : Finset V, 2 ≤ s.card → 2 ≤ sᶜ.card → m.cutCount s = 3 → m.Colorable
def TutteThreePieces.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (m : Multi V),
    (∀ v, m.degree v = 5) → ¬ m.HasPerfectMatching → m.HasTutteThreePieces
def TutteOddPieces.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (m : Multi V),
    (∀ v, m.degree v = 5) → ¬ m.HasPerfectMatching → m.HasTutteThreeOddPieces
lemma cutThreeColorable_of_hub_and_nonHub.{u}
    (hB3 : CutThreeHubColorable.{u}) (hC_nonhub : CutThreeNonHubColorable.{u}) :
    CutThreeColorable.{u} := by
  intro V _ _ m ih hdeg s hs1 hs2 hcut
  by_cases hhub : m.HasCutHub s
  · exact hB3 m ih hdeg s hs1 hs2 hcut hhub
  · exact hC_nonhub m ih hdeg s hs1 hs2 hcut hhub
lemma tutteThreePieces_of_odd.{u} (hD : TutteOddPieces.{u}) : TutteThreePieces.{u} :=
  fun m hreg hnpm => (hD m hreg hnpm).toPieces
theorem colorable_of_blackboxes_with_pm.{u}
    (PM : ∀ {W : Type u} [Fintype W] [DecidableEq W], Multi W → Prop)
    (hA : ∀ {W : Type u} [Fintype W] [DecidableEq W] (m : Multi W),
      (∀ v, m.degree v = 5) → PM m → m.Colorable)
    (hB1 : CutOneColorable.{u})
    (hC : CutThreeColorable.{u})
    (hD : ∀ {W : Type u} [Fintype W] [DecidableEq W] (m : Multi W),
      (∀ v, m.degree v = 5) → ¬ PM m → m.HasTutteThreePieces)
    {V : Type u} [Fintype V] (m : Multi V) (hdeg : ∀ v, m.degree v ≤ 5) :
    m.Colorable := by
  suffices hmain : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] (m : Multi W),
      Fintype.card W = n → (∀ v, m.degree v ≤ 5) → m.Colorable by
    exact hmain (Fintype.card V) m rfl hdeg
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro W _ m hcard hdeg
    classical
    have ih : SmallerColorable.{u} (Fintype.card W) := by
      intro U _ _ mU hlt hdegU
      exact ih_n (Fintype.card U) (hcard ▸ hlt) mU rfl hdegU
    by_cases hEmpty : IsEmpty W
    · refine ⟨isEmptyElim, fun x => isEmptyElim x, ?_, ?_, ?_, ?_, ?_⟩ <;>
        intro x <;> exact isEmptyElim x
    have hNonempty : Nonempty W := not_isEmpty_iff.mp hEmpty
    refine Multi.colorable_of_at_most_one_deficient ?_ m hdeg
    intro G hGdeg hGdef
    have hex_s : ∃ s : W, ∀ v, v ≠ s → G.degree v = 5 := by
      by_cases hlt5 : ∃ s : W, G.degree s < 5
      · obtain ⟨s, hs⟩ := hlt5
        refine ⟨s, fun v hvs => ?_⟩
        have hnotlt : ¬ G.degree v < 5 := fun hv => hvs (hGdef v s hv hs)
        have hle := hGdeg v
        omega
      · simp only [not_exists, not_lt] at hlt5
        obtain ⟨s⟩ := hNonempty
        exact ⟨s, fun v _ => le_antisymm (hGdeg v) (hlt5 v)⟩
    obtain ⟨s, hdeg_other⟩ := hex_s
    by_contra hnc
    have hmin : IsMinimalCounterexample.{u} G := ⟨hGdeg, hnc, ih⟩
    have hconn : ∀ S : Finset W, G.cutCount S = 0 → S = ∅ ∨ S = Finset.univ :=
      hmin.connected
    have hs_ge : 3 ≤ G.degree s := hmin.min_degree_ge_three s
    have hno1 : ∀ S : Finset W, 2 ≤ S.card → 2 ≤ Sᶜ.card → G.cutCount S ≠ 1 :=
      fun S h1 h2 hcut1 => hnc (hB1 G ih hGdeg S h1 h2 hcut1)
    have hno3 : ∀ S : Finset W, 2 ≤ S.card → 2 ≤ Sᶜ.card → G.cutCount S ≠ 3 :=
      fun S h1 h2 hcut3 => hnc (hC G ih hGdeg S h1 h2 hcut3)
    by_cases hreg_s : G.degree s = 5
    · have hreg : ∀ v, G.degree v = 5 := by
        intro v
        by_cases hvs : v = s
        · subst hvs; exact hreg_s
        · exact hdeg_other v hvs
      have hnpm : ¬ PM G := fun hpm => hnc (hA G hreg hpm)
      obtain ⟨_, C, _, _, _, hcutC, _⟩ := hD G hreg hnpm
      rcases hcutC 0 with h1 | h3
      · exact Multi.cutCount_ne_one_of_min_deg_ge_three G s hs_ge hdeg_other hno1 (C 0) h1
      · have hds := (Multi.cutCount_eq_three_cases G s hdeg_other hno3 h3).2
        omega
    · have hs_lt : G.degree s < 5 := by have := hGdeg s; omega
      have hH_reg : ∀ p : Bool × W, (G.double s).degree p = 5 :=
        G.degree_double s (hGdeg s) hdeg_other
      have hH_nc : ¬ (G.double s).Colorable := fun hcol => hnc (G.colorable_of_double s hcol)
      have hH_npm : ¬ PM (G.double s) := fun hpm => hH_nc (hA (G.double s) hH_reg hpm)
      have hH_tutte : (G.double s).HasTutteThreePieces := hD (G.double s) hH_reg hH_npm
      exact Multi.not_hasTutteThreePieces_double G s hdeg_other hs_ge hs_lt hconn hno1 hno3 hH_tutte
theorem colorable_of_blackboxes.{u}
    (hA : RegularMatchingColorable.{u})
    (hB1 : CutOneColorable.{u})
    (hC : CutThreeColorable.{u})
    (hD : TutteThreePieces.{u})
    {V : Type u} [Fintype V] (m : Multi V) (hdeg : ∀ v, m.degree v ≤ 5) :
    m.Colorable :=
  colorable_of_blackboxes_with_pm (fun m => m.HasPerfectMatching) hA hB1 hC hD m hdeg
theorem colorable_of_blackboxes_odd.{u}
    (hA : RegularMatchingColorable.{u})
    (hB1 : CutOneColorable.{u})
    (hC : CutThreeColorable.{u})
    (hD : TutteOddPieces.{u})
    {V : Type u} [Fintype V] (m : Multi V) (hdeg : ∀ v, m.degree v ≤ 5) :
    m.Colorable :=
  colorable_of_blackboxes hA hB1 hC (tutteThreePieces_of_odd hD) m hdeg
theorem colorable_of_blackboxes_split.{u}
    (hA : RegularMatchingColorable.{u})
    (hB1 : CutOneColorable.{u})
    (hB3 : CutThreeHubColorable.{u})
    (hC_nonhub : CutThreeNonHubColorable.{u})
    (hD : TutteOddPieces.{u})
    {V : Type u} [Fintype V] (m : Multi V) (hdeg : ∀ v, m.degree v ≤ 5) :
    m.Colorable :=
  colorable_of_blackboxes_odd hA hB1 (cutThreeColorable_of_hub_and_nonHub hB3 hC_nonhub) hD m hdeg
theorem colorable_of_blackboxes_type0.{u}
    (hA : RegularMatchingColorable.{0})
    (hB1 : CutOneColorable.{0})
    (hC : CutThreeColorable.{0})
    (hD : TutteOddPieces.{0})
    {V : Type u} [Fintype V] (m : Multi V) (hdeg : ∀ v, m.degree v ≤ 5) :
    m.Colorable := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hdeg' : ∀ i : Fin (Fintype.card V), (m.comap e).degree i ≤ 5 := by
    intro i
    rw [Multi.degree_comap]
    exact hdeg (e i)
  have hcol' : (m.comap e).Colorable :=
    colorable_of_blackboxes_odd.{0} hA hB1 hC hD (m.comap e) hdeg'
  exact (Multi.colorable_comap_iff m e).mp hcol'
theorem colorable_of_blackboxes_split_type0.{u}
    (hA : RegularMatchingColorable.{0})
    (hB1 : CutOneColorable.{0})
    (hB3 : CutThreeHubColorable.{0})
    (hC_nonhub : CutThreeNonHubColorable.{0})
    (hD : TutteOddPieces.{0})
    {V : Type u} [Fintype V] (m : Multi V) (hdeg : ∀ v, m.degree v ≤ 5) :
    m.Colorable :=
  colorable_of_blackboxes_type0 hA hB1 (cutThreeColorable_of_hub_and_nonHub hB3 hC_nonhub) hD m hdeg
theorem cutOneColorable_of_small_cut.{u} : CutOneColorable.{u} :=
  fun m ih hdeg s hs1 hs2 hcut1 =>
    Multi.colorable_of_small_cut m s (Or.inl hcut1) hs1 hs2 hdeg ih
theorem cutThreeColorable_of_small_cut.{u} : CutThreeColorable.{u} :=
  fun m ih hdeg s hs1 hs2 hcut3 =>
    Multi.colorable_of_small_cut m s (Or.inr hcut3) hs1 hs2 hdeg ih
theorem tutteOddPieces_of_threeSmallOddCuts.{u} : TutteOddPieces.{u} := by
  intro V _ _ m hreg hnpm
  obtain ⟨u, pieces, hcard, hdisj, hprops⟩ := Multi.threeSmallOddCuts m hreg hnpm
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin 3 ≃ Q := (Q.equivFinOfCardEq hQcard).symm
  let C : Fin 3 → Finset V := fun i => (e i).val
  have hmem : ∀ i, C i ∈ pieces := fun i => hQP (e i).property
  refine ⟨u, C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hneC : C i ≠ C j := fun heq => hij (e.injective (Subtype.ext heq))
    exact hdisj (hmem i) (hmem j) hneC
  · intro i
    exact (hprops (C i) (hmem i)).2.1
  · intro i
    have hodd : Odd (C i).card := (hprops (C i) (hmem i)).1
    obtain ⟨k, hk⟩ := hodd
    exact Finset.card_pos.mp (by omega)
  · intro i
    exact (hprops (C i) (hmem i)).1
  · intro i
    exact (hprops (C i) (hmem i)).2.2.1
  · intro i x hx y hy hpos
    have hsub := (hprops (C i) (hmem i)).2.2.2 x hx
    have hnbr : y ∈ m.support.neighborFinset x := (m.support.mem_neighborFinset x y).mpr hpos
    exact hsub (Finset.mem_sdiff.mpr ⟨hnbr, hy⟩)
theorem colorable_of_regular_matching.{u}
    (hA : RegularMatchingColorable.{u})
    {V : Type u} [Fintype V] (m : Multi V) (hdeg : ∀ v, m.degree v ≤ 5) :
    m.Colorable :=
  colorable_of_blackboxes_odd hA cutOneColorable_of_small_cut cutThreeColorable_of_small_cut
    tutteOddPieces_of_threeSmallOddCuts m hdeg
theorem colorable_of_regular_matching_type0.{u}
    (hA : RegularMatchingColorable.{0})
    {V : Type u} [Fintype V] (m : Multi V) (hdeg : ∀ v, m.degree v ≤ 5) :
    m.Colorable :=
  colorable_of_blackboxes_type0 hA cutOneColorable_of_small_cut cutThreeColorable_of_small_cut
    tutteOddPieces_of_threeSmallOddCuts m hdeg
end MultFive
end
section -- FiveRegularSubdivision
namespace Kostochka.FiveRegular.Subdivision
open SimpleGraph Finset
variable {V E : Type*}
structure Family (V E : Type*) where
  left : E → V
  right : E → V
abbrev Node (V E : Type*) := V ⊕ (E ⊕ E)
private def base (v : V) : Node V E := .inl v
private def lmid (e : E) : Node V E := .inr (.inl e)
private def rmid (e : E) : Node V E := .inr (.inr e)
private def connectedPair (D : Family V E) : Node V E → Node V E → Prop
  | .inl v, .inr (.inl e) | .inr (.inl e), .inl v => v = D.left e
  | .inl v, .inr (.inr e) | .inr (.inr e), .inl v => v = D.right e
  | .inr (.inl e), .inr (.inr f) | .inr (.inr f), .inr (.inl e) => e = f
  | _, _ => False
def graph (D : Family V E) : SimpleGraph (Node V E) where
  Adj := connectedPair D
  symm.symm := by
    rintro (u|u|u) (v|v|v) <;> exact id
  loopless.irrefl := by
    rintro (v|e|e) <;> exact id
private def leftEdge (D : Family V E) (e : E) : (graph D).edgeSet :=
  ⟨s(base (D.left e), lmid e), by exact Eq.refl _⟩
private def midEdge (D : Family V E) (e : E) : (graph D).edgeSet :=
  ⟨s(lmid e, rmid e), by exact Eq.refl _⟩
private def rightEdge (D : Family V E) (e : E) : (graph D).edgeSet :=
  ⟨s(base (D.right e), rmid e), by exact Eq.refl _⟩
noncomputable def edgeEquiv (D : Family V E) : (E ⊕ (E ⊕ E)) ≃ (graph D).edgeSet := by
  classical
  let f : E ⊕ (E ⊕ E) → (graph D).edgeSet := Sum.elim (leftEdge D) (Sum.elim (midEdge D) (rightEdge D))
  apply Equiv.ofBijective f
  constructor
  · rintro (e|e|e) (e'|e'|e') h <;>
      have h' := congrArg Subtype.val h <;>
      simp_all [f, leftEdge, midEdge, rightEdge, base, lmid, rmid, Sym2.eq]
  · rintro ⟨⟨u,v⟩, hadj⟩
    have hh : (graph D).Adj u v := hadj
    rcases u with v₁ | e₁ | e₁ <;> rcases v with v₂ | e₂ | e₂ <;>
      simp only [graph, connectedPair] at hh <;> try contradiction
    · refine ⟨.inl e₂, Subtype.ext ?_⟩
      change s(base (D.left e₂),lmid e₂) = s(base v₁,lmid e₂)
      rw [hh]
    · refine ⟨.inr (.inr e₂), Subtype.ext ?_⟩
      change s(base (D.right e₂),rmid e₂) = s(base v₁,rmid e₂)
      rw [hh]
    · refine ⟨.inl e₁, Subtype.ext ?_⟩
      change s(base (D.left e₁),lmid e₁) = s(lmid e₁,base v₂)
      rw [hh, Sym2.eq_swap]
    · refine ⟨.inr (.inl e₁), Subtype.ext ?_⟩
      change s(lmid e₁,rmid e₁) = s(lmid e₁,rmid e₂)
      rw [hh]
    · refine ⟨.inr (.inr e₁), Subtype.ext ?_⟩
      change s(base (D.right e₁), rmid e₁) = s(rmid e₁, base v₂)
      rw [hh, Sym2.eq_swap]
    · refine ⟨.inr (.inl e₁), Subtype.ext ?_⟩
      change s(lmid e₁,rmid e₁) = s(rmid e₁,lmid e₂)
      rw [hh, Sym2.eq_swap]
@[simp] private theorem enum_left (D : Family V E) (e : E) :
    edgeEquiv D (.inl e) = leftEdge D e := rfl
@[simp] private theorem enum_mid (D : Family V E) (e : E) :
    edgeEquiv D (.inr (.inl e)) = midEdge D e := rfl
@[simp] private theorem enum_right (D : Family V E) (e : E) :
    edgeEquiv D (.inr (.inr e)) = rightEdge D e := rfl
instance (D : Family V E) [DecidableEq V] [DecidableEq E] : DecidableRel (graph D).Adj := by
  rintro (u|u|u) (v|v|v) <;> unfold graph <;> dsimp [connectedPair] <;> infer_instance
variable [Fintype E] [DecidableEq V] [DecidableEq E]
def coloredDegree (D : Family V E) (f : E → Bool) (v : V) (b : Bool) : ℕ :=
  (∑ e, if v = D.left e ∧ f e = b then 1 else 0) +
  (∑ e, if v = D.right e ∧ f e = b then 1 else 0)
variable [Fintype V]
def simpleDegree {W : Type*} [DecidableEq W] (G : SimpleGraph W) [Fintype G.edgeSet]
    (f : G.edgeSet → Bool) (v : W) (b : Bool) : ℕ :=
  ∑ e, if v ∈ e.val ∧ f e = b then 1 else 0
private theorem count_base (D : Family V E) (f : (graph D).edgeSet → Bool) (v : V) (b : Bool) :
    simpleDegree (graph D) f (base v) b =
      (∑ e, if v = D.left e ∧ f (leftEdge D e) = b then 1 else 0) +
      (∑ e, if v = D.right e ∧ f (rightEdge D e) = b then 1 else 0) := by
  unfold simpleDegree
  rw [← (edgeEquiv D).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [leftEdge, midEdge, rightEdge, Sym2.mem_iff, base, lmid, rmid, Finset.sum_boole]
  congr 1 <;> symm <;> apply Finset.sum_boole
private theorem count_lmid (D : Family V E) (f : (graph D).edgeSet → Bool) (e : E) (b : Bool) :
    simpleDegree (graph D) f (lmid e) b =
      (if f (leftEdge D e) = b then 1 else 0) + (if f (midEdge D e) = b then 1 else 0) := by
  unfold simpleDegree
  rw [← (edgeEquiv D).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [leftEdge, midEdge, rightEdge, Sym2.mem_iff, base, lmid, rmid, ite_and]
  congr 2
private theorem count_rmid (D : Family V E) (f : (graph D).edgeSet → Bool) (e : E) (b : Bool) :
    simpleDegree (graph D) f (rmid e) b =
      (if f (midEdge D e) = b then 1 else 0) + (if f (rightEdge D e) = b then 1 else 0) := by
  unfold simpleDegree
  rw [← (edgeEquiv D).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [leftEdge, midEdge, rightEdge, Sym2.mem_iff, base, lmid, rmid, ite_and]
  congr 2
theorem pullback_balanced (D : Family V E) (f : (graph D).edgeSet → Bool)
    (h : ∀ v, simpleDegree (graph D) f v true = simpleDegree (graph D) f v false) :
    ∃ g : E → Bool, ∀ v, coloredDegree D g v true = coloredDegree D g v false := by
  have agree (e : E) : f (leftEdge D e) = f (rightEdge D e) := by
    have h₁ := h (lmid e)
    have h₂ := h (rmid e)
    simp only [count_lmid, count_rmid] at h₁ h₂
    cases hl : f (leftEdge D e) <;> cases hm : f (midEdge D e) <;>
      cases hr : f (rightEdge D e) <;> simp [hl, hm, hr] at *
  refine ⟨fun e => f (leftEdge D e), fun v => ?_⟩
  simpa only [count_base, ← agree, coloredDegree] using h (base v)
def Joined (D : Family V E) (v w : V) : Prop :=
  ∃ e, (v = D.left e ∧ w = D.right e) ∨ (w = D.left e ∧ v = D.right e)
omit [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] in
private theorem endpoint_reachable (D : Family V E) (e : E) :
    (graph D).Reachable (base (D.left e)) (base (D.right e)) := by
  have h₁ : (graph D).Adj (base (D.left e)) (lmid e) := rfl
  have h₂ : (graph D).Adj (lmid e) (rmid e) := rfl
  have h₃ : (graph D).Adj (rmid e) (base (D.right e)) := rfl
  exact h₁.reachable.trans (h₂.reachable.trans h₃.reachable)
omit [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V] in
theorem preconnected (D : Family V E)
    (h : ∀ v w, Relation.ReflTransGen (Joined D) v w) : (graph D).Preconnected := by
  have hbase (v w : V) : (graph D).Reachable (base v) (base w) := by
    induction h v w with
    | refl => exact .refl _
    | tail _ hw ih =>
      rcases hw with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ih.trans (endpoint_reachable D e)
      · exact ih.trans (endpoint_reachable D e).symm
  have attach (x : Node V E) : ∃ v, (graph D).Reachable x (base v) := by
    rcases x with v|e|e
    · exact ⟨v, .refl _⟩
    · exact ⟨D.left e, (show (graph D).Adj (lmid e) (base (D.left e)) from rfl).reachable⟩
    · exact ⟨D.right e, (show (graph D).Adj (rmid e) (base (D.right e)) from rfl).reachable⟩
  intro x y
  obtain ⟨v, hv⟩ := attach x
  obtain ⟨w, hw⟩ := attach y
  exact hv.trans ((hbase v w).trans hw.symm)
theorem card_edges (D : Family V E) :
    Fintype.card (graph D).edgeSet = 3 * Fintype.card E := by
  rw [← Fintype.card_congr (edgeEquiv D)]
  simp [Fintype.card_sum]
  omega
private theorem simpleDegree_eq_subgraph_degree {W : Type*} [Fintype W] [DecidableEq W]
    (G H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (hle : H ≤ G)
    (color : G.edgeSet → Bool) (b : Bool) (spec : ∀ e, color e = b ↔ e.val ∈ H.edgeSet)
    (v : W) : simpleDegree G color v b = H.degree v := by
  classical
  unfold simpleDegree
  rw [← H.card_incidenceSet_eq_degree, Finset.sum_boole, Nat.cast_id, ← Fintype.card_coe]
  apply Fintype.card_congr
  exact {
    toFun := fun e =>
      let hit := (Finset.mem_filter.mp e.property).2
      ⟨e.val.val, (spec _).mp hit.2, hit.1⟩
    invFun := fun e =>
      let edge : G.edgeSet := ⟨e.val, edgeSet_mono hle e.property.1⟩
      ⟨edge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property.2, (spec edge).mpr e.property.1⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
theorem balanced_of_partition {W : Type*} [Fintype W] [DecidableEq W] (G H₁ H₂ : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (cover : H₁ ⊔ H₂ = G) (disj : Disjoint H₁ H₂)
    (degrees : ∀ v, H₁.degree v = H₂.degree v) :
    ∃ f, ∀ v, simpleDegree G f v true = simpleDegree G f v false := by
  classical
  let f : G.edgeSet → Bool := fun e => decide (e.val ∈ H₁.edgeSet)
  have left_spec (e : G.edgeSet) : f e = true ↔ e.val ∈ H₁.edgeSet := by simp [f]
  have right_spec (e : G.edgeSet) : f e = false ↔ e.val ∈ H₂.edgeSet := by
    have hU : G.edgeSet ⊆ H₁.edgeSet ∪ H₂.edgeSet := by rw [← cover, edgeSet_sup]
    have hin : e.val ∈ H₁.edgeSet ∨ e.val ∈ H₂.edgeSet := hU e.property
    have hi : e.val ∈ H₁.edgeSet → e.val ∈ H₂.edgeSet → False :=
      fun h₁ h₂ => Set.disjoint_left.mp (disjoint_edgeSet.mpr disj) h₁ h₂
    simp only [f, decide_eq_false_iff_not]
    exact ⟨fun h => hin.resolve_left h, fun h h' => hi h' h⟩
  refine ⟨f, fun v => ?_⟩
  rw [simpleDegree_eq_subgraph_degree G H₁ (cover ▸ le_sup_left) f true left_spec,
      simpleDegree_eq_subgraph_degree G H₂ (cover ▸ le_sup_right) f false right_spec, degrees]
private theorem simpleDegree_const {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (v : W) : simpleDegree G (fun _ => true) v true = G.degree v := by
  apply simpleDegree_eq_subgraph_degree G G le_rfl
  exact fun e => ⟨fun _ => e.property, fun _ => rfl⟩
theorem even_degrees (D : Family V E)
    (h : ∀ v, Even (coloredDegree D (fun _ => true) v true)) :
    ∀ x, Even ((graph D).degree x) := by
  rintro (v|e|e) <;> rw [← simpleDegree_const]
  · change Even (simpleDegree (graph D) (fun _ => true) (base v) true)
    simpa [count_base, coloredDegree] using h v
  · change Even (simpleDegree (graph D) (fun _ => true) (lmid e) true)
    simp [count_lmid]
  · change Even (simpleDegree (graph D) (fun _ => true) (rmid e) true)
    simp [count_rmid]
end Kostochka.FiveRegular.Subdivision
end
section -- FiveRegularLayers
namespace Kostochka.FiveRegular
open Subdivision SimpleGraph
variable {V E : Type*}
def FamilyIncident (D : Family V E) (v : V) (e : E) : Prop :=
  v = D.left e ∨ v = D.right e
def FamilyMeet (D : Family V E) (e f : E) : Prop :=
  ∃ v, FamilyIncident D v e ∧ FamilyIncident D v f
inductive EdgePart where
  | matching
  | factor (side : Bool)
  | exceptional
  deriving DecidableEq
structure StageTwo (D : Family V E) (side : V → Bool) (part : E → EdgePart)
    (marked : V → Prop) (separate : Bool → E → E → Prop) where
  vertex : V → Fin 3
  edge : E → Fin 3
  properVertex : ∀ e, ¬marked (D.left e) → ¬marked (D.right e) →
    side (D.left e) = side (D.right e) → vertex (D.left e) ≠ vertex (D.right e)
  properEdge : ∀ b e f, part e = .factor b → part f = .factor b →
    e ≠ f → FamilyMeet D e f → edge e ≠ edge f
  properIncidence : ∀ b v e, side v = b → ¬marked v → part e = .factor b →
    FamilyIncident D v e → vertex v ≠ edge e
  properSpokes : ∀ b e f, separate b e f → edge e ≠ edge f
def contracted (D : Family V E) {Q : Type*} (q : V → Q) (part : E → EdgePart)
    (b : Bool) : Family Q {e : E // part e = .factor b} :=
  ⟨fun e => q (D.left e.val), fun e => q (D.right e.val)⟩
structure ContractedPalette (D : Family V E) (side : V → Bool) (part : E → EdgePart)
    (marked : V → Prop) (b : Bool) {Q : Type*} (q : V → Q) where
  vertex : V → Fin 3
  edge : {e : E // part e = .factor b} → Fin 3
  properVertex : ∀ e, side (D.left e) = b → side (D.right e) = b →
    ¬marked (D.left e) → ¬marked (D.right e) → vertex (D.left e) ≠ vertex (D.right e)
  properEdge : ∀ e f, e ≠ f → FamilyMeet (contracted D q part b) e f → edge e ≠ edge f
  properIncidence : ∀ v e, side v = b → ¬marked v →
    FamilyIncident (contracted D q part b) (q v) e → vertex v ≠ edge e
noncomputable def stageTwoOfContractions {D : Family V E} {side : V → Bool} {part : E → EdgePart}
    {marked : V → Prop} {separate : Bool → E → E → Prop} {Q : Bool → Type*}
    (q : (b : Bool) → V → Q b)
    (P : ∀ b, ContractedPalette D side part marked b (q b))
    (spokes : ∀ b e f, separate b e f → ∃ (he : part e = .factor b) (hf : part f = .factor b),
      e ≠ f ∧ FamilyMeet (contracted D (q b) part b) ⟨e, he⟩ ⟨f, hf⟩) :
    StageTwo D side part marked separate := by
  classical
  let vc (v : V) := (P (side v)).vertex v
  let ec (e : E) := match h : part e with
    | .factor b => (P b).edge ⟨e, h⟩
    | _ => 0
  have hcol (b : Bool) (e : E) (he : part e = .factor b) : ec e = (P b).edge ⟨e, he⟩ := by
    dsimp only [ec]
    split <;> rename_i h
    · have eq := EdgePart.factor.inj (h.symm.trans he)
      subst b
      rfl
    all_goals simp_all
  have incident (b : Bool) (v : V) (e : E) (he : part e = .factor b)
      (hv : FamilyIncident D v e) :
      FamilyIncident (contracted D (q b) part b) (q b v) ⟨e, he⟩ := by
    rcases hv with h | h
    · exact Or.inl (congrArg (q b) h)
    · exact Or.inr (congrArg (q b) h)
  refine ⟨vc, ec, ?_, ?_, ?_, ?_⟩
  · intro e hl hr hs
    intro hv
    apply (P (side (D.left e))).properVertex e rfl hs.symm hl hr
    exact hv.trans (congrArg (fun b => (P b).vertex (D.right e)) hs.symm)
  · intro b e f he hf hne hm
    obtain ⟨v, hve, hvf⟩ := hm
    rw [hcol b e he, hcol b f hf]
    exact (P b).properEdge _ _ (fun eq => hne (congrArg Subtype.val eq))
      ⟨q b v, incident _ _ _ _ hve, incident _ _ _ _ hvf⟩
  · intro b v e hs hfree he hv
    intro eq
    exact (P b).properIncidence v ⟨e, he⟩ hs hfree (incident _ _ _ _ hv)
      (((congrArg (fun d => (P d).vertex v) hs.symm).trans eq).trans (hcol b e he))
  · intro b e f h
    obtain ⟨he, hf, hn, hm⟩ := spokes b e f h
    rw [hcol b e he, hcol b f hf]
    exact (P b).properEdge _ _ (fun eq => hn (congrArg Subtype.val eq)) hm
structure CompletedLayers (D : Family V E) (side : V → Bool) (layer : E → Option Bool) where
  vertex : V → Fin 3
  edge : E → Fin 3
  properVertex : ∀ e, side (D.left e) = side (D.right e) →
    vertex (D.left e) ≠ vertex (D.right e)
  properEdge : ∀ b e f, layer e = some b → layer f = some b →
    e ≠ f → FamilyMeet D e f → edge e ≠ edge f
  properIncidence : ∀ v e, layer e = some (side v) → FamilyIncident D v e → vertex v ≠ edge e
private def palette (b : Bool) (c : Fin 3) : Fin 7 :=
  if b then ⟨c.val + 3, by omega⟩ else ⟨c.val, by omega⟩
private theorem palette_eq {b d : Bool} {c e : Fin 3} :
    palette b c = palette d e ↔ b = d ∧ c = e := by
  cases b <;> cases d <;> simp [palette, Fin.ext_iff] <;> omega
private theorem palette_ne_top (b : Bool) (c : Fin 3) : palette b c ≠ 6 := by
  cases b <;> simp [palette, Fin.ext_iff] <;> omega
def ProperTotal (D : Family V E) (vertex : V → Fin 7) (edge : E → Fin 7) : Prop :=
  (∀ e, vertex (D.left e) ≠ vertex (D.right e)) ∧
  (∀ e f, e ≠ f → FamilyMeet D e f → edge e ≠ edge f) ∧
  (∀ v e, FamilyIncident D v e → vertex v ≠ edge e)
theorem CompletedLayers.total {D : Family V E} {side : V → Bool} {layer : E → Option Bool}
    (P : CompletedLayers D side layer)
    (matching : ∀ e f, layer e = none → layer f = none → FamilyMeet D e f → e = f) :
    ∃ vertex edge, ProperTotal D vertex edge := by
  let ec e := match layer e with
    | some b => palette b (P.edge e)
    | none => 6
  refine ⟨fun v => palette (side v) (P.vertex v), ec, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨hs, hv⟩ := palette_eq.mp he
    exact P.properVertex e hs hv
  · intro e f hne hm he
    cases hl : layer e with
    | none =>
      cases hr : layer f with
      | none => exact hne (matching e f hl hr hm)
      | some d => exact palette_ne_top d _ (by simpa [ec, hl, hr] using he.symm)
    | some b =>
      cases hr : layer f with
      | none => exact palette_ne_top b _ (by simpa [ec, hl, hr] using he)
      | some d =>
        obtain ⟨rfl, h⟩ := palette_eq.mp (by simpa [ec, hl, hr] using he)
        exact P.properEdge b e f hl hr hne hm h
  · intro v e hm he
    cases hl : layer e with
    | none => exact palette_ne_top _ _ (by simpa [ec, hl] using he)
    | some b =>
      obtain ⟨h, h'⟩ := palette_eq.mp (by simpa [ec, hl] using he)
      exact P.properIncidence v e (h ▸ hl) hm h'
end Kostochka.FiveRegular
end
section -- MultiFamily
namespace MultFive.Multi
open Finset SimpleGraph Kostochka.FiveRegular Subdivision
variable {V : Type*} (m : Multi V)
def copies : Sym2 V → ℕ := Sym2.lift ⟨m.count,m.symm⟩
abbrev Edge := Σ p : Sym2 V, Fin (m.copies p)
noncomputable def family : Family V m.Edge where
  left e := e.1.out.1
  right e := e.1.out.2
theorem family_pair (e : m.Edge) : s(m.family.left e, m.family.right e) = e.1 := e.1.out_eq
theorem family_incident_iff (v : V) (e : m.Edge) : FamilyIncident m.family v e ↔ v ∈ e.1 := by
  rw [← m.family_pair e, Sym2.mem_iff]; rfl
theorem family_loopless (e : m.Edge) : m.family.left e ≠ m.family.right e := by
  intro eq
  have h : 0 < m.copies e.1 := Nat.zero_lt_of_lt e.2.isLt
  rw [← m.family_pair e, eq] at h
  exact (m.loopless _ ▸ h : 0 < 0).false
private noncomputable def bag (ec : m.Edge → Fin 7) (p : Sym2 V) : Finset (Fin 7) :=
  univ.image (fun i : Fin (m.copies p) => ec ⟨p,i⟩)
theorem colorable_of_family (vc : V → Fin 7) (ec : m.Edge → Fin 7)
    (vertices : ∀ e, vc (m.family.left e) ≠ vc (m.family.right e))
    (edges : ∀ e f, e ≠ f → FamilyMeet m.family e f → ec e ≠ ec f)
    (avoids : ∀ v e, FamilyIncident m.family v e → vc v ≠ ec e) : m.Colorable := by
  classical
  refine ⟨vc, fun x y => m.bag ec s(x,y), ?_⟩
  constructor
  · intro x y; rw [Sym2.eq_swap]
  · intro x y
    unfold bag
    rw [card_image_of_injective]
    · exact Fintype.card_fin _
    · intro i j eq
      by_contra ne
      have diff : (⟨s(x,y),i⟩ : m.Edge) ≠ ⟨s(x,y),j⟩ := fun h => ne (by simpa using h)
      exact edges _ _ diff ⟨x, (m.family_incident_iff _ _).mpr (Sym2.mem_mk_left _ _),
        (m.family_incident_iff _ _).mpr (Sym2.mem_mk_left _ _)⟩ eq
  · intro x y hp
    let e : m.Edge := ⟨s(x,y), ⟨0, hp⟩⟩
    have h := vertices e
    obtain ⟨hx,hy⟩ | ⟨hy,hx⟩ := Sym2.eq_iff.mp (m.family_pair e)
    · simpa [hx,hy] using h
    · simpa [hx,hy] using h.symm
  · intro x y hx
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    exact avoids x ⟨s(x,y),i⟩ ((m.family_incident_iff _ _).mpr (Sym2.mem_mk_left _ _)) hi.symm
  · intro x y z ne
    apply Finset.disjoint_left.mpr
    intro hue h₁ h₂
    obtain ⟨i,_,e₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨j,_,e₂⟩ := Finset.mem_image.mp h₂
    let e : m.Edge := ⟨s(x,y),i⟩
    let f : m.Edge := ⟨s(x,z),j⟩
    have diff : e ≠ f := by
      intro eq
      have pair : s(x,y) = s(x,z) := congrArg Sigma.fst eq
      rcases Sym2.eq_iff.mp pair with h | h <;> grind
    exact edges e f diff ⟨x, (m.family_incident_iff _ _).mpr (Sym2.mem_mk_left _ _),
      (m.family_incident_iff _ _).mpr (Sym2.mem_mk_left _ _)⟩ (e₁.trans e₂.symm)
end MultFive.Multi
namespace MultFive
open SimpleGraph
theorem simple_totalColorable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : (ofSimple G).Colorable) : G.TotalColorable 7 := by
  classical
  obtain ⟨vc,ec,valid⟩ := h
  let bag : Sym2 V → Finset (Fin 7) := Sym2.lift ⟨ec, valid.symmetric⟩
  have ne (e : G.edgeSet) : (bag e.val).Nonempty := by
    obtain ⟨p, hp⟩ := e
    induction p using Sym2.ind with
    | _ x y =>
      have hsz := valid.size x y
      change (ec x y).card = (if G.Adj x y then 1 else 0) at hsz
      apply Finset.card_pos.mp
      change 0 < (ec x y).card
      rw [hsz, if_pos (show G.Adj x y from hp)]
      decide
  let color (e : G.edgeSet) := (ne e).choose
  refine ⟨Sum.elim vc color, ?_, ?_, ?_⟩
  · intro x y xy
    exact valid.vertices x y (by simp [ofSimple,xy])
  · rintro ⟨e,he⟩ ⟨f,hf⟩ diff ⟨v,ve,vf⟩ eq
    obtain ⟨x,rfl⟩ := Sym2.mem_iff_exists.mp ve
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp vf
    change color ⟨s(v,x),he⟩ = color ⟨s(v,y),hf⟩ at eq
    have xy : x ≠ y := fun e => diff (Subtype.ext (congrArg (fun u => s(v,u)) e))
    exact (Finset.disjoint_left.mp (valid.disjoint v x y xy)) (ne ⟨s(v,x),he⟩).choose_spec
      (show color ⟨s(v,x),he⟩ ∈ ec v y from eq.symm ▸ (ne ⟨s(v,y),hf⟩).choose_spec)
  · rintro v ⟨e,he⟩ ve eq
    obtain ⟨x,rfl⟩ := Sym2.mem_iff_exists.mp ve
    change vc v = color ⟨s(v,x),he⟩ at eq
    exact valid.avoids v x (show vc v ∈ ec v x from eq.symm ▸ (ne ⟨s(v,x),he⟩).choose_spec)
end MultFive
end
section -- MultiClosure
namespace MultFive
universe u
theorem simple_of_regular_matching (color : RegularMatchingColorable.{u})
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (bound : ∀ v, G.degree v ≤ 5) : G.TotalColorable 7 := by
  apply simple_totalColorable G
  apply colorable_of_regular_matching color
  intro v
  simpa [degree_ofSimple] using bound v
end MultFive
end
open SimpleGraph MultFive

private lemma totalColorable_iff_behzad {V : Type} (G : SimpleGraph V) (k : ℕ) :
    G.TotalColorable k ↔
      ∃ (cv : V → Fin k) (ce : G.edgeSet → Fin k),
        OMA.S_opg_behzads_conjecture.IsTotalColoring G cv ce := by
  constructor
  · rintro ⟨c, hv, he, hi⟩
    exact ⟨fun v => c (Sum.inl v), fun e => c (Sum.inr e), hv, he, fun e v h => (hi v e h).symm⟩
  · rintro ⟨cv, ce, hv, he, hi⟩
    exact ⟨Sum.elim cv ce, hv, he, fun v e h => (hi e v h).symm⟩

private lemma totalColorable_mono_behzad {V : Type} (G : SimpleGraph V) {m n : ℕ}
    (hmn : m ≤ n) (hm : G.TotalColorable m) : G.TotalColorable n := by
  obtain ⟨c, hv, he, hi⟩ := hm
  refine ⟨fun x => Fin.castLE hmn (c x), ?_, ?_, ?_⟩
  · intro u v huv h; exact hv u v huv (Fin.castLE_injective hmn h)
  · intro e f hef hinc h; exact he e f hef hinc (Fin.castLE_injective hmn h)
  · intro v e hve h; exact hi v e hve (Fin.castLE_injective hmn h)

theorem OMA.solution : OMA.R_opg_behzads_conjecture_R2_H1_R2.H1 := by
  classical
  constructor
  · intro V _ G _ h3 h4
    rw [← totalColorable_iff_behzad]
    by_cases h3eq : G.maxDegree = 3
    · have hle : G.totalChromaticNumber ≤ G.maxDegree + 2 := OMA.TotalC3.h1_main G (Or.inr h3eq)
      have hmem : G.TotalColorable G.totalChromaticNumber := by
        simpa [SimpleGraph.totalChromaticNumber] using
          (Nat.sInf_mem (s := {n | G.TotalColorable n}) ⟨_, G.totalColorable_card_add_card⟩)
      exact totalColorable_mono_behzad G hle hmem
    · have h4eq : G.maxDegree = 4 := by omega
      rw [h4eq]
      exact TotalFive.six_colors_of_degree_le_four G (fun v => h4eq ▸ G.degree_le_maxDegree v)
  · intro V _ G _ degree uncolored
    have uncolored' : ¬ G.TotalColorable 7 := fun h => uncolored ((totalColorable_iff_behzad G 7).mp h)
    by_contra noCounterexample
    apply uncolored'
    apply MultFive.simple_of_regular_matching _ G (fun v => degree ▸ G.degree_le_maxDegree v)
    intro W wFinite _ m regular matched
    by_contra noColor
    apply noCounterexample
    refine ⟨W, wFinite, m.support, m.count, m.symm, m.loopless, regular,
      fun _ _ => Iff.rfl, matched, ?_⟩
    rintro ⟨vc, ec, symmetric, size, vertices, avoids, disjoint⟩
    exact noColor ⟨vc, ec, ⟨symmetric, size, vertices, avoids, disjoint⟩⟩
