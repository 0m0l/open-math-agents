import OMAStatements.S_mo_261898

-- Problem: mo-261898
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Set Function Cardinal Filter OMA.S_mo_261898
open scoped Classical Cardinal

namespace Pod

section Tower

variable {B : Type} [CompleteBooleanAlgebra B] {π : ℕ → B → B}

theorem projection_anti (h : tower π) {n m : ℕ} (hn : n ≤ m) (b : B) :
    π m b ≤ π n b := by
  exact (h.2.1 n (π m b)).trans (h.2.2.2.2.1 n m hn b).le

theorem localize (h : tower π) {n m : ℕ} (hn : n ≤ m) (b c : B) :
    π m (b ⊓ (π n c)ᶜ) = π m b ⊓ (π n c)ᶜ := by
  have fix : π m (π n c)ᶜ = (π n c)ᶜ := by
    refine le_antisymm (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_)) (h.2.1 _ _)
    rw [← h.2.2.2.2.2.1 n m hn, compl_inf_eq_bot, h.2.2.1]
  have he := h.2.2.2.2.2.1 m m le_rfl b (π n c)ᶜ
  rwa [fix] at he

theorem pure_down (h : tower π) {n m : ℕ} (hn : n ≤ m) {q p : B}
    (hp : pureAt π m q p) : pureAt π n q p := by
  refine ⟨hp.1, ?_⟩
  rw [← h.2.2.2.2.1 n m hn q, hp.2, h.2.2.2.2.1 n m hn p]

-- If a prefix were lost in the limit, restrict the tail to the missing
-- part. Its coherent projections would have a nonzero lower bound.
theorem fusion (h : tower π) (f : ℕ → B) (ht : ∀ n, threaded π (f n))
    (hf : ∀ n, pureAt π n (f (n+1)) (f n)) :
    ∃ p, threaded π p ∧ ∀ n, pureAt π n p (f n) := by
  let p := ⨅ n, f n
  have lower (n) : p ≤ f n := iInf_le f n
  have anti : Antitone f := antitone_nat_of_succ_le fun n => (hf n).1
  have eq (n k : ℕ) (hn : n ≤ k) : π n (f k) = π n (f n) := by
    induction k, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (pure_down h hk (hf k)).2.trans ih
  have he (n) : π n p = π n (f n) := by
    refine le_antisymm (h.1 n (lower n)) ?_
    by_contra hn
    let g := fun k => π k (f (max n k) ⊓ (π n p)ᶜ)
    have hg (k) : g k ≠ ⊥ ∧ π k (g k) = g k ∧ π k (g (k+1)) = g k := by
      refine ⟨?_, h.2.2.2.2.1 _ _ le_rfl _, ?_⟩
      · apply ne_bot_of_le_ne_bot _ (h.2.1 _ _)
        intro hz
        have hd := congrArg (π n) hz
        rw [localize h le_rfl, eq n _ (le_max_left _ _), h.2.2.1] at hd
        exact hn (disjoint_compl_right_iff.mp (disjoint_iff.mpr hd))
      · unfold g
        rw [h.2.2.2.2.1 k (k+1) (Nat.le_succ _) _]
        rcases le_or_gt n k with hnk | hkn
        · rw [max_eq_right hnk, max_eq_right (hnk.trans (Nat.le_succ _)),
            localize h hnk, localize h hnk, (hf k).2]
        · rw [max_eq_left hkn.le, max_eq_left (show k+1 ≤ n from hkn)]
    have hl : (⨅ k, g k) ≤ p := by
      refine le_iInf fun i => ?_
      rw [← (ht i).2]
      refine le_iInf fun j => ?_
      let k := max i j
      refine iInf_le_of_le k ((projection_anti h (le_max_right i j) _).trans (h.1 j ?_))
      exact inf_le_left.trans (anti ((le_max_left i j).trans (le_max_right n k)))
    have hd : (⨅ k, g k) ≤ (π n p)ᶜ := by
      apply iInf_le_of_le n
      unfold g
      rw [localize h le_rfl]
      exact inf_le_right
    exact h.2.2.2.2.2.2.2.2 g hg
      (bot_unique ((le_inf (hl.trans (h.2.1 n p)) hd).trans inf_compl_eq_bot.le))
  refine ⟨p, ⟨?_, ?_⟩, fun n => ⟨lower n, he n⟩⟩
  · intro hz
    have h0 := he 0
    rw [hz, h.2.2.1] at h0
    exact (ne_bot_of_le_ne_bot (ht 0).1 (h.2.1 0 (f 0))) h0.symm
  · refine le_antisymm (le_iInf fun i => ?_) (le_iInf fun k => h.2.1 _ _)
    rw [← (ht i).2]
    exact le_iInf fun k => iInf_le_of_le k (h.1 k (lower i))

-- A maximal family separated in the nth prefix algebra covers every
-- positive refinement of p in the sense of prefix compatibility.
theorem separated (h : tower π) (n : ℕ) (p : B) (D : Set B)
    (pos : ∀ t ∈ D, t ≠ ⊥)
    (dense : ∀ u, u ≠ ⊥ → u ≤ p → ∃ t ∈ D, t ≤ u) :
    ∃ S ⊆ D, S.PairwiseDisjoint (π n) ∧ S.Countable ∧
      ∀ u, u ≠ ⊥ → u ≤ p → ∃ s ∈ S, u ⊓ π n s ≠ ⊥ := by
  let C := {S : Set B | S ⊆ D ∧ S.PairwiseDisjoint (π n)}
  have chain : ∀ c ⊆ C, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ C, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hh _
    refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩,
      fun _ hs => subset_sUnion_of_mem hs⟩
    intro x hx y hy hxy
    obtain ⟨s, hs, hxs⟩ := mem_sUnion.mp hx
    obtain ⟨t, ht, hyt⟩ := mem_sUnion.mp hy
    obtain ⟨r, hr, sr, tr⟩ := hh.directedOn s hs t ht
    exact (hc hr).2 (sr hxs) (tr hyt) hxy
  obtain ⟨S, _, hS⟩ := zorn_subset_nonempty C chain ∅ ⟨empty_subset _, by simp⟩
  have sub : S ⊆ D := hS.1.1
  have pd : S.PairwiseDisjoint (π n) := hS.1.2
  refine ⟨S, sub, pd, ?_, ?_⟩
  · apply countable_of_injective_of_countable_image (f := π n)
    · intro x hx y hy he
      by_contra hne
      have hd : Disjoint (π n x) (π n y) := pd hx hy hne
      rw [he] at hd
      exact (ne_bot_of_le_ne_bot (pos y (sub hy)) (h.2.1 n y)) (disjoint_self.mp hd)
    · apply h.2.2.2.2.2.2.1 n
      · rintro _ ⟨x, _, rfl⟩
        exact h.2.2.2.2.1 _ _ le_rfl _
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
        exact pd hx hy (fun he => hne (congrArg _ he))
  · intro u hu hup
    obtain ⟨t, ht, htu⟩ := dense u hu hup
    by_contra! hn
    have hd (s) (hs : s ∈ S) : Disjoint (π n t) (π n s) := by
      rw [disjoint_iff, ← h.2.2.2.2.2.1 n n le_rfl]
      have hz := bot_unique ((inf_le_inf_right (π n s) htu).trans (hn s hs).le)
      rw [hz, h.2.2.1]
    have hi : insert t S ∈ C := ⟨insert_subset ht sub, pd.insert fun s hs _ => hd s hs⟩
    have htS : t ∈ S := hS.2 hi (subset_insert _ _) (mem_insert _ _)
    exact (ne_bot_of_le_ne_bot (pos t ht) (h.2.1 n t)) (disjoint_self.mp (hd t htS))

-- The thread hull of the join restricts to the original thread on
-- each of the pairwise disjoint prefixes.
theorem restrict_mix (h : tower π) {n : ℕ} {S : Set B} (hd : S.PairwiseDisjoint (π n))
    {s : B} (hs : s ∈ S) (ht : threaded π s) :
    (⨅ k, π k (sSup S)) ⊓ π n s ≤ s := by
  have hl : sSup S ⊓ π n s ≤ s := by
    rw [inf_comm, inf_sSup_eq]
    refine iSup_le fun t => iSup_le fun hts => ?_
    by_cases he : s = t
    · exact inf_le_right.trans he.ge
    · have hij : Disjoint (π n s) (π n t) := hd hs hts he
      exact (disjoint_iff.mp (hij.mono_right (h.2.1 n t))).le.trans bot_le
  apply le_trans _ ht.2.le
  refine le_iInf fun k => ?_
  let m := max n k
  calc
    _ ≤ π m (sSup S) ⊓ π n s := inf_le_inf_right _ (iInf_le _ m)
    _ = π m (sSup S ⊓ π n s) := (h.2.2.2.2.2.1 n m (le_max_left _ _) _ _).symm
    _ ≤ π m s := h.1 m hl
    _ ≤ π k s := projection_anti h (le_max_right _ _) _

def hits (A : Set B) (u : B) := {a ∈ A | u ⊓ a ≠ ⊥}

theorem hits_mono {A : Set B} {u v : B} (hu : u ≤ v) : hits A u ⊆ hits A v :=
  fun _ ha => ⟨ha.1, ne_bot_of_le_ne_bot ha.2 (inf_le_inf_right _ hu)⟩

theorem refine_hits (h : tower π) {A : Set B} (ha : A.Pairwise Disjoint)
    (u : B) (hu : u ≠ ⊥) :
    ∃ t, threaded π t ∧ t ≤ u ∧ (hits A t).Subsingleton := by
  have dense := h.2.2.2.2.2.2.2.1
  by_cases hn : (hits A u).Nonempty
  · obtain ⟨a, haa, hne⟩ := hn
    obtain ⟨t, ht, htu⟩ := dense _ hne
    have eq (b) (hb : b ∈ hits A t) : b = a := by
      by_contra he
      exact hb.2 (disjoint_iff.mp ((ha haa hb.1 (Ne.symm he)).mono_left (htu.trans inf_le_right)))
    exact ⟨t, ht, htu.trans inf_le_left, fun x hx y hy => (eq x hx).trans (eq y hy).symm⟩
  · obtain ⟨t, ht, htu⟩ := dense _ hu
    exact ⟨t, ht, htu, fun x hx => (hn ⟨x, hits_mono htu hx⟩).elim⟩

theorem thin (h : tower π) (A : Set B) (ha : A.Pairwise Disjoint)
    (n : ℕ) (p : B) (hp : threaded π p) :
    ∃ q, threaded π q ∧ pureAt π n q p ∧ (hits A q).Countable := by
  let D := {t | threaded π t ∧ t ≤ p ∧ (hits A t).Subsingleton}
  have dense : ∀ u, u ≠ ⊥ → u ≤ p → ∃ t ∈ D, t ≤ u := by
    intro u hu hup
    obtain ⟨t, ht, htu, hs⟩ := refine_hits h ha u hu
    exact ⟨t, ⟨ht, htu.trans hup, hs⟩, htu⟩
  obtain ⟨S, sub, pd, cnt, cover⟩ := separated h n p D (fun _ ht => ht.1.1) dense
  let q := ⨅ k, π k (sSup S)
  have hsup : sSup S ≤ q := le_iInf fun k => h.2.1 _ _
  have hlow (k) : q ≤ π k (sSup S) := iInf_le _ k
  have hqp : q ≤ p := by
    apply le_trans _ hp.2.le
    exact le_iInf fun k => (hlow k).trans (h.1 k (sSup_le fun _ hs => (sub hs).2.1))
  have hpre : π n q = π n p := by
    refine le_antisymm (h.1 n hqp) ?_
    have hle : p ≤ π n q := by
      rw [← disjoint_compl_right_iff, disjoint_iff]
      by_contra hn
      obtain ⟨s, hs, hne⟩ := cover _ hn inf_le_left
      apply hne
      have hsq : π n s ≤ π n q := h.1 n ((le_sSup hs).trans hsup)
      exact disjoint_iff.mp ((disjoint_compl_left_iff.mpr hsq).mono_left inf_le_right)
    exact (h.1 n hle).trans (h.2.2.2.2.1 n n le_rfl q).le
  refine ⟨q, ⟨?_, ?_⟩, ⟨hqp, hpre⟩, ?_⟩
  · intro hz
    rw [hz, h.2.2.1] at hpre
    exact (ne_bot_of_le_ne_bot hp.1 (h.2.1 n p)) hpre.symm
  · refine le_antisymm (le_iInf fun k => ?_) (le_iInf fun k => h.2.1 _ _)
    exact iInf_le_of_le k ((h.1 k (hlow k)).trans (h.2.2.2.2.1 k k le_rfl _).le)
  · have hc : (⋃ s ∈ S, hits A s).Countable :=
      cnt.biUnion (fun s hs => (sub hs).2.2.countable)
    apply hc.mono
    rintro a ⟨haa, hne⟩
    obtain ⟨s, hs, hpos⟩ := cover _ hne (inf_le_left.trans hqp)
    refine mem_biUnion hs ⟨haa, ne_bot_of_le_ne_bot hpos ?_⟩
    exact le_inf ((inf_le_inf_right _ inf_le_left).trans
      (restrict_mix h pd hs (sub hs).1)) (inf_le_left.trans inf_le_right)

theorem tower_result (h : tower π) : axiomA π := by
  refine ⟨?_, fun n _ _ => pure_down h (Nat.le_succ n), fusion h, thin h⟩
  intro p q hp hq
  exact ⟨fun hq' => hq'.1, fun hq' => ⟨hq',
    (h.2.2.2.1 q hq.1).trans (h.2.2.2.1 p hp.1).symm⟩⟩

end Tower

theorem mathias : mathiasFacts := by
  intro F h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n p hp
    obtain ⟨m, hm⟩ := hp.1.bddAbove
    obtain ⟨i, hi, hgt⟩ := (h p.2 hp.2.2 hp.2.1).exists_gt (max m n)
    refine ⟨(insert i p.1, p.2), ⟨hp.1.insert i, hp.2⟩,
      ⟨subset_insert _ _, Subset.rfl, ?_⟩, i, mem_insert _ _, (le_max_right _ _).trans hgt.le⟩
    intro j hj hj'
    obtain rfl := (mem_insert_iff.mp hj).resolve_right hj'
    exact ⟨fun k hk => (hm hk).trans_lt ((le_max_left _ _).trans_lt hgt), mem_sInter.mp hi⟩
  · intro A hA p hp
    exact ⟨(p.1, insert A p.2), ⟨hp.1, hp.2.1.insert A, insert_subset hA hp.2.2⟩,
      ⟨Subset.rfl, subset_insert _ _, fun _ hi hn => (hn hi).elim⟩, mem_insert _ _⟩
  · intro p q hp hq he
    refine ⟨(p.1, p.2 ∪ q.2), ⟨hp.1, hp.2.1.union hq.2.1, union_subset hp.2.2 hq.2.2⟩,
      ⟨Subset.rfl, subset_union_left, fun _ hi hn => (hn hi).elim⟩,
      he.ge, subset_union_right, fun _ hi hn => (hn (he.le hi)).elim⟩
  · refine ⟨fun n => (Iic n, ∅), fun n => ⟨⟨finite_Iic _, finite_empty, empty_subset _⟩,
      Iic_subset_Iic.mpr (Nat.le_succ n), Subset.rfl, ?_⟩, ?_⟩
    · intro i _ hi
      exact ⟨fun j hj => lt_of_le_of_lt hj (lt_of_not_ge hi), fun _ hA => hA.elim⟩
    · rintro ⟨p, hp, hps⟩
      obtain ⟨n, hn⟩ := hp.1.exists_notMem
      exact hn ((hps n).1 self_mem_Iic)

theorem real_of_meets {F G} (h : meets F G) : pseudo F (added G) := by
  constructor
  · refine infinite_of_forall_exists_gt fun n => ?_
    obtain ⟨p, hp, i, hi, hni⟩ := h.2.2.1 (n+1)
    exact ⟨i, ⟨p, hp, hi⟩, hni⟩
  · intro A hA
    obtain ⟨p, hp, ha⟩ := h.2.2.2 A hA
    apply (h.1 p hp).1.subset
    rintro i ⟨⟨q, hq, hi⟩, hia⟩
    obtain ⟨r, _, hrp, hrq⟩ := h.2.1 p hp q hq
    exact by_contra fun hn => hia ((hrp.2.2 i (hrq.1 hi) hn).2 A ha)

theorem largeFamily : ∃ F : Family, centered F ∧ ¬solved F := by
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (cofinite : Filter ℕ)
  refine ⟨(U : Filter ℕ).sets, ?_, ?_⟩
  · intro D hD hd
    have hm : ⋂₀ D ∈ (U : Filter ℕ) := (sInter_mem hd).mpr (fun _ ha => hD ha)
    intro hf
    have hc : (⋂₀ D)ᶜ ∈ (U : Filter ℕ) := hU (mem_cofinite.mpr (by simpa))
    exact (Ultrafilter.compl_mem_iff_notMem.mp hc) hm
  · rintro ⟨x, hx, hp⟩
    obtain ⟨t, u, rfl, hd, he⟩ := hx.exists_union_disjoint_cardinal_eq_of_infinite
    have hiff : t.Infinite ↔ u.Infinite := by
      rw [← infinite_coe_iff, ← infinite_coe_iff, ← aleph0_le_mk_iff, ← aleph0_le_mk_iff, he]
    have ht : t.Infinite := by
      intro h
      exact hx (h.union (show u.Finite from not_infinite.mp fun hu => hiff.mpr hu h))
    rcases U.mem_or_compl_mem t with hm | hm
    · exact (hiff.mp ht) ((hp t hm).subset (fun _ hi => ⟨Or.inr hi,
        fun hj => Set.disjoint_left.mp hd hj hi⟩))
    · exact ht ((hp tᶜ hm).subset (fun _ hi => ⟨Or.inl hi, fun hj => hj hi⟩))

theorem second (hc : #(Set ℕ) ≤ Order.succ ℵ₁)
    (hl : ∀ F : Family, #F ≤ ℵ₁ → centered F → solved F) : pIsSecond := by
  obtain ⟨F, hF, hn⟩ := largeFamily
  exact ⟨hl, F, le_antisymm ((mk_set_le F).trans hc)
    (le_of_not_gt fun h => hn (hl F (Order.lt_succ_iff.mp h) hF)), hF, hn⟩

section Iteration

variable {K X : Type} [LinearOrder K]

theorem visible {H : Record K X} {G : K → Set Cond} (hm : marks H G) (a i : K) :
    used (past H a) i ↔ i < a := by
  by_cases hi : i < a
  · obtain ⟨x, hx, _⟩ := hm i 0
    refine iff_of_true ⟨decide (0 ∈ added (G i)), x, ?_⟩ hi
    simp [past, hi, hx]
  · simp [used, past, hi]

theorem stable (c : Catalog K X) (e : K ≃ K × K) (H : Record K X) {i a : K}
    (hi : (e i).1 < a) : item c e (past H a) i = item c e H i := by
  have h : past (past H a) (e i).1 = past H (e i).1 := by
    funext j
    by_cases hj : j < (e i).1
    · simp [past, hj, hj.trans hi]
    · simp [past, hj]
  unfold item
  rw [h]

theorem too_many (hK : #K = Order.succ ℵ₁) (hs : ∀ i : K, #(Iic i) ≤ ℵ₁)
    (a i : K) (f : Ioi a → Iic i) (hf : Injective f) : False := by
  have h : #(Ioi a) ≤ ℵ₁ := (mk_le_of_injective hf).trans (hs i)
  have hb := mk_union_le (Iic a) (Ioi a)
  rw [Iic_union_Ioi, mk_univ, hK] at hb
  apply (Order.lt_succ (ℵ₁ : Cardinal.{0})).not_ge
  exact hb.trans ((add_le_add (hs a) h).trans (add_eq_self aleph0_lt_aleph_one.le).le)

theorem global_result : iterationResult := by
  intro K X _ wf e c H G R hK hs hc cover hm keep meet
  refine ⟨visible hm, second (hc.trans hK.le) ?_⟩
  intro F hsize hcen
  by_contra hn
  obtain ⟨a, b, hab⟩ := cover F hsize
  obtain ⟨i, hi⟩ := e.surjective (a, b)
  have select (s : Ioi a) : ∃ j : Iic i,
      pseudo (item c e H j) (added (G s)) ∧ ¬∃ x ∈ R s, pseudo (item c e H j) x := by
    let W := waiting c e (past H s) (R s)
    have ha : (e i).1 < s.val := by rw [hi]; exact s.property
    have he : item c e (past H s) i = F := by
      rw [stable c e H ha]
      unfold item
      rw [hi]
      exact hab
    have hw : i ∈ W := by
      refine ⟨(visible hm _ _).mpr ha, he.symm ▸ hcen, ?_⟩
      rw [he]
      exact fun ⟨x, _, hx⟩ => hn ⟨x, hx⟩
    have hne : W.Nonempty := ⟨i, hw⟩
    let j := wf.min W hne
    have hj : j ∈ W := wf.min_mem W hne
    have hj' := stable c e H ((visible hm _ _).mp hj.1)
    refine ⟨⟨j, wf.min_le hw⟩, ?_⟩
    change pseudo (item c e H j) _ ∧ ¬∃ x ∈ R s, pseudo (item c e H j) x
    rw [← hj']
    refine ⟨?_, hj.2.2⟩
    have hp := real_of_meets (meet s)
    rw [chooseFamily, dif_pos hne] at hp
    exact hp
  choose f hf using select
  have distinct (s t : Ioi a) (hlt : s < t) : f s ≠ f t := by
    intro heq
    have hp := (hf s).1
    rw [heq] at hp
    exact (hf t).2 ⟨_, keep _ _ hlt, hp⟩
  apply too_many hK hs a i f
  intro s t heq
  exact le_antisymm (le_of_not_gt fun h => distinct t s h heq.symm)
    (le_of_not_gt fun h => distinct s t h heq)

end Iteration

end Pod

theorem OMA.solution : type_of% @OMA.S_mo_261898.main := by
  exact ⟨fun _ _ _ h => Pod.tower_result h, Pod.mathias, Pod.global_result⟩
