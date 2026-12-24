import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1

/-
# Erdős 810. A quadratic inequality for arbitrary edge samples

An occurrence is a copy of a host edge in one of t groups. Repetitions
are allowed even within a group. Charge for the squared multiplicities
of the edges across groups and for conflicting pairs within groups.
There is no matching constraint, no prescribed size of a group and no
restriction to n groups. H2 asks only for a bounded normalized cost.

H1, proved below, transfers that cost to a tradeoff valid for *every*
forbidden set in the original host. The converse uses the parent's
packing lemma. The asymptotic existence assertion in H2 is open.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1

open Finset SimpleGraph Filter

/-- A finite estimate for arbitrary copies, groups and conflicts. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m t n : ℕ)
    (e : Fin m → V) (g : Fin m → Fin t) (F : SimpleGraph (Fin m)),
    let Q := ∑ v : V, (univ.filter (fun a => e a = v)).card ^ 2
    0 < m →
    ∀ U : Finset V, ∃ I : Finset (Fin m),
      (∀ a ∈ I, e a ∉ U) ∧ (∀ a ∈ I, ∀ b ∈ I, g a = g b) ∧
      F.IsIndepSet (↑I : Set (Fin m)) ∧
      n ^ 2 * m ^ 2 ≤ (U.card + n * I.card) *
        (n ^ 2 * Q + n * t * (m + 2 * F.edgeSet.ncard))

/-- The host is fixed for the whole sample. F must count all pairs
in a group that repeat an edge, meet, or lie opposite in a host cycle. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (G : SimpleGraph (Fin n)) (m t : ℕ) (e : Fin m → Sym2 (Fin n))
      (g : Fin m → Fin t) (F : SimpleGraph (Fin m)),
      0 < m ∧ (∀ a, e a ∈ G.edgeSet) ∧
      (∀ a b, a ≠ b → g a = g b → e a = e b → F.Adj a b) ∧
      (∀ a b, a ≠ b → g a = g b → ∀ v x y : Fin n,
        e a = s(v,x) → e b = s(v,y) → F.Adj a b) ∧
      (∀ a b, a ≠ b → g a = g b → ∀ v x y z : Fin n,
        Erdos810.IsC4 G v x y z → e a = s(v,x) → e b = s(y,z) → F.Adj a b) ∧
      n ^ 2 * (∑ v : Sym2 (Fin n), (univ.filter (fun a => e a = v)).card ^ 2) +
        n * t * (m + 2 * F.edgeSet.ncard) ≤ C * m ^ 2

/-- A small forbidden set cannot capture many copies unless the
multiplicities have large second moment. -/
theorem loss_bound {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (e : Fin m → V) (U : Finset V) :
    (univ.filter (fun a => e a ∈ U)).card ^ 2 ≤
      U.card * (∑ v : V, ((univ : Finset (Fin m)).filter (fun a => e a = v)).card ^ 2) := by
  let d := fun v : V => (univ.filter (fun a => e a = v)).card
  rw [← sum_card_fiberwise_eq_card_filter univ U e]
  calc
    (∑ v ∈ U, d v) ^ 2 ≤ U.card * (∑ v ∈ U, d v ^ 2) := by
      simpa using sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℕ)) d
    _ ≤ U.card * (∑ v : V, d v ^ 2) :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ U))

/-- Select inside a restricted vertex set, charging conflicts to the
original graph even when some vertices have already been deleted. -/
theorem choose_inside {V : Type} [Fintype V] [DecidableEq V] (S : Finset V)
    (F : SimpleGraph V) :
    ∃ I : Finset V, I ⊆ S ∧ F.IsIndepSet (↑I : Set V) ∧
      S.card ^ 2 ≤ I.card * (S.card + 2 * F.edgeSet.ncard) := by
  classical
  let G : SimpleGraph S := F.induce (↑S : Set V)
  obtain ⟨T, hT, hsize⟩ := OMA.R_Erdos810_erdos_810_R3.selection S G
  have hedge : G.edgeSet.ncard ≤ F.edgeSet.ncard := by
    let f : G ↪g F := SimpleGraph.Embedding.induce (↑S : Set V)
    simpa only [Set.fintypeCard_eq_ncard] using
      Fintype.card_le_of_embedding (SimpleGraph.Embedding.mapEdgeSet f)
  let i : S ↪ V := Function.Embedding.subtype (· ∈ S)
  refine ⟨T.map i, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨x, _, rfl⟩ := mem_map.mp hv
    exact x.property
  · intro v hv w hw hne hadj
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hw
    exact hT hx hy (fun hxy => hne (congrArg i hxy)) hadj
  · rw [card_map]
    rw [Fintype.card_coe] at hsize
    exact hsize.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hedge) _))

/-- Two-term Cauchy–Schwarz combines the losses without rounding. -/
theorem combine {a b x y z w : ℕ} (ha : a ^ 2 ≤ x * y) (hb : b ^ 2 ≤ z * w) :
    (a + b) ^ 2 ≤ (x + z) * (y + w) := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Fin 2))
    (r := ![a, b]) (f := ![x, z]) (g := ![y, w])
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    (by intro i _; fin_cases i
        · exact ha
        · exact hb)
  simpa [Fin.sum_univ_two] using h

theorem transfer : H1 := by
  classical
  intro V _ _ m t n e g F Q hm U
  let D := univ.filter (fun a => e a ∈ U)
  let R := univ.filter (fun a => e a ∉ U)
  have hsplit : D.card + R.card = m := by
    simpa only [card_univ, Fintype.card_fin] using
      card_filter_add_card_filter_not (s := univ) (fun a => e a ∈ U)
  obtain ⟨J, hj, hind, hcount⟩ := choose_inside R F
  let X := fun i => J.filter (fun a => g a = i)
  have hsum : (∑ i, (X i).card) = J.card := by
    unfold X
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun _ _ => mem_univ _)]
  have hne : (univ : Finset (Fin t)).Nonempty := ⟨g ⟨0, hm⟩, mem_univ _⟩
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => (X i).card) hne
  have hjx : J.card ≤ t * (X i).card := by
    rw [← hsum]
    simpa using (sum_le_sum hi : (∑ j, (X j).card) ≤ ∑ _j : Fin t, (X i).card)
  have hx : X i ⊆ J := filter_subset _ _
  refine ⟨X i, fun _ h => (mem_filter.mp (hj (hx h))).2, ?_, ?_, ?_⟩
  · exact fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  · exact hind.mono (show (↑(X i) : Set (Fin m)) ⊆ ↑J from hx)
  · let B := m + 2 * F.edgeSet.ncard
    have hD : (n * D.card) ^ 2 ≤ U.card * (n ^ 2 * Q) := by
      rw [mul_pow, mul_left_comm]
      exact Nat.mul_le_mul_left _ (loss_bound e U)
    have hR : (n * R.card) ^ 2 ≤ n * (X i).card * (n * t * B) := by
      have hc : R.card ^ 2 ≤ t * (X i).card * B :=
        hcount.trans (Nat.mul_le_mul hjx (Nat.add_le_add_right (by omega) _))
      rw [mul_pow]
      exact (Nat.mul_le_mul_left (n ^ 2) hc).trans_eq (by ring)
    have h := combine hD hR
    rw [← mul_add, hsplit, mul_pow] at h
    exact h

theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3_H2_R1.H2 := by
  classical
  rintro extract ⟨C, hC, ev⟩
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [ev, eventually_gt_atTop 0] with n hn hn0
  obtain ⟨G, m, t, e, g, F, hm, he, rep, meet, opp, hcost⟩ := hn
  refine ⟨G, ?_⟩
  intro U hu
  obtain ⟨I, away, same, hi, hraw⟩ := extract _ m t n e g F hm U
  have hb : n ^ 2 ≤ C * (U.card + n * I.card) := by
    apply le_of_mul_le_mul_right _ (pow_pos hm 2)
    exact (hraw.trans (Nat.mul_le_mul_left _ hcost)).trans_eq (by ring)
  have safe {a b} (ha : a ∈ I) (hb : b ∈ I) (hne : a ≠ b) : ¬ F.Adj a b :=
    (F.isIndepSet_iff.mp hi) ha hb hne
  have inj : Set.InjOn e (↑I : Set (Fin m)) := by
    intro a ha b hb h
    by_contra hne
    exact safe ha hb hne (rep a b hne (same a ha b hb) h)
  refine ⟨I.image e, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact he a
  · intro v x y hx hy
    obtain ⟨a, ha, hax⟩ := mem_image.mp hx
    obtain ⟨b, hb, hby⟩ := mem_image.mp hy
    by_cases h : a = b
    · subst b
      rcases Sym2.eq_iff.mp (hax.symm.trans hby) with heq | heq
      · exact heq.2
      · exact heq.2.trans heq.1
    exact (safe ha hb h (meet a b h (same a ha b hb) v x y hax hby)).elim
  · intro v x y z cyc hx hy
    obtain ⟨a, ha, hax⟩ := mem_image.mp hx
    obtain ⟨b, hb, hby⟩ := mem_image.mp hy
    have h : a ≠ b := by
      rintro rfl
      rcases Sym2.eq_iff.mp (hax.symm.trans hby) with h | h
      · exact cyc.1.2.1 h.1
      · exact cyc.1.2.2.1 h.1
    exact safe ha hb h (opp a b h (same a ha b hb) v x y z cyc hax hby)
  · apply Finset.disjoint_left.mpr
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact away a ha
  · rw [card_image_of_injOn inj]
    apply le_of_mul_le_mul_left _ hn0
    rw [← sq, show n * (2 * C * I.card) = 2 * (C * (n * I.card)) by ring]
    rw [mul_add] at hb
    rw [mul_assoc] at hu
    omega

/-- If no host edge is repeated, the overlap cost equals the mass. -/
theorem cost_injective {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (e : Fin m → V) (hinj : Function.Injective e) :
    (∑ v : V, (univ.filter (fun a => e a = v)).card ^ 2) = m := by
  calc
    _ = ∑ v : V, (univ.filter (fun a => e a = v)).card := by
      refine sum_congr rfl fun v _ => ?_
      have h : (univ.filter (fun a => e a = v)).card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        exact hinj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      interval_cases k : (univ.filter (fun a => e a = v)).card <;> rfl
    _ = m := by
      rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun _ _ => mem_univ _)]
      simp

/-- Conversely, assign each edge in the packed union to one group
containing it. This attains zero conflicts with t = n. -/
theorem necessary : OMA.R_Erdos810_erdos_810_R3_H2_R1.H2 → H2 := by
  classical
  rintro ⟨L, hL, ev⟩
  refine ⟨2 * L, by positivity, ?_⟩
  filter_upwards [ev, eventually_gt_atTop 0] with n hn hn0
  obtain ⟨G, ha⟩ := hn
  let P := fun S : Finset (Sym2 (Fin n)) =>
    (↑S : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
    (∀ v x y : Fin n, s(v,x) ∈ S → s(v,y) ∈ S → x = y) ∧
    (∀ a b c d : Fin n, Erdos810.IsC4 G a b c d → s(a,b) ∈ S → s(c,d) ∉ S)
  have hp : P ∅ := ⟨by simp, by simp, by simp⟩
  obtain ⟨M, hm, hd⟩ := OMA.R_Erdos810_erdos_810_R3_H2_R1.packing _ n L P hp ha
  let T := univ.biUnion M
  change n ^ 2 ≤ L * T.card at hd
  have hT : 0 < T.card := Nat.pos_of_mul_pos_left ((pow_pos hn0 2).trans_le hd)
  let f := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let e : Fin T.card → Sym2 (Fin n) := fun a => (f a).val
  have inj : Function.Injective e := Subtype.val_injective.comp f.injective
  have ex (a) : ∃ i, e a ∈ M i := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (show e a ∈ T from (f a).property)
    exact ⟨i, hi⟩
  choose g hg using ex
  refine ⟨G, T.card, n, e, g, ⊥, hT, fun a => (hm (g a)).1 (hg a), ?_, ?_, ?_, ?_⟩
  · exact fun a b ne _ he => (ne (inj he)).elim
  · intro a b ne h v x y hx hy
    have ha := hg a
    have hb := hg b
    rw [h, hx] at ha
    rw [hy] at hb
    have hxy := (hm (g b)).2.1 v x y ha hb
    exact (ne (inj (by rw [hx, hy, hxy]))).elim
  · intro a b _ h v x y z cyc hx hy
    have ha := hg a
    have hb := hg b
    rw [h, hx] at ha
    rw [hy] at hb
    exact ((hm (g b)).2.2 v x y z cyc ha hb).elim
  · rw [cost_injective e inj]
    simp only [edgeSet_bot, Set.ncard_empty, mul_zero, add_zero]
    calc
      _ = 2 * T.card * n ^ 2 := by ring
      _ ≤ 2 * T.card * (L * T.card) := Nat.mul_le_mul_left _ hd
      _ = 2 * L * T.card ^ 2 := by ring

theorem equivalence : OMA.R_Erdos810_erdos_810_R3_H2_R1.H2 ↔ H2 :=
  ⟨necessary, main transfer⟩

end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1
