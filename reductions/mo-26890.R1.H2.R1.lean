import OMAReductions.R_mo_26890_R1
import Mathlib

/-!
Reduction of step H2 of mo-26890.R1 (odd base cases k = 3 and k = 5).
The case k = 3 is proved in full below: a 3-edge-connected graph is expanded into a cubic
3-edge-connected graph (each vertex replaced by a prism ring), three pairwise edge-disjoint
trails are linked there by induction over nontrivial 3-edge cuts, and the trails are projected back.
Auxiliary constructions are stated inline or obtained from existence lemmas (no extra definitions).
The case k = 5 remains, split by whether G is 6-edge-connected:
H1 is the exactly-5-edge-connected case, H2 the 6-edge-connected case.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2eb954c80231d4ee48cd75196ea6c7e1e14c469a/proofs/WrittenOnTheWallII.GraphConjecture189.conjecture189.R2.H2.R1.H2.R1.H1.lean#L345-L805 (via LTS Wiki)
namespace OMA.BondyK
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma chain_sub {R : V → V → Prop} {l l₁ : List V} (h : l.IsChain R) (hs : l₁ <:+: l) :
    l₁.IsChain R := by
  obtain ⟨s, t, rfl⟩ := hs
  exact (List.isChain_append.mp (List.isChain_append.mp h).1).2.1
lemma chain_pre {R : V → V → Prop} {l l₁ : List V} (h : l.IsChain R) (hs : l₁ <+: l) :
    l₁.IsChain R := by
  obtain ⟨t, rfl⟩ := hs
  exact (List.isChain_append.mp h).1
lemma getLast?_app_cons (p q : List V) (y : V) :
    (p ++ y :: q).getLast? = (y :: q).getLast? := by
  rw [List.getLast?_append, List.getLast?_cons]; rfl
lemma erase_loops {R : V → V → Prop} : ∀ l : List V, l.IsChain R →
    ∃ l' : List V, l'.Nodup ∧ l'.IsChain R ∧ l'.head? = l.head? ∧
      l'.getLast? = l.getLast? ∧ ∀ z ∈ l', z ∈ l
  | [], _ => ⟨[], List.nodup_nil, List.isChain_nil, rfl, rfl, fun _ h => h⟩
  | z :: t, h => by
    obtain ⟨t', hnd, hch, hhd, hlast, hsub⟩ := erase_loops t (List.isChain_cons.mp h).2
    by_cases hz : z ∈ t'
    · obtain ⟨u, w, rfl⟩ := List.append_of_mem hz
      have ht : t ≠ [] := by
        rintro rfl; exact absurd (hsub z (by simp)) (by simp)
      obtain ⟨c, hc⟩ : ∃ c, t.getLast? = some c := by
        cases h' : t.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h') ht
        | some c => exact ⟨c, rfl⟩
      refine ⟨z :: w, hnd.sublist (List.sublist_append_right u _), hch.right_of_append, rfl,
        ?_, ?_⟩
      · rw [getLast?_app_cons] at hlast
        rw [hlast, hc, List.getLast?_cons, hc]; rfl
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub a (by simp [ha]))
    · refine ⟨z :: t', List.nodup_cons.mpr ⟨hz, hnd⟩,
        hch.cons (fun y hy => (List.isChain_cons.mp h).1 y (by rw [← hhd]; exact hy)), rfl,
        by rw [List.getLast?_cons, List.getLast?_cons, hlast], ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub a ha)
lemma sep_chain {A B S : Finset V} (hS : (∀ zZl, (List.Nodup zZl ∧ List.IsChain G.Adj zZl ∧ (∃ zZa ∈ (A : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (S : Finset _))) {l : List V}
    (hch : l.IsChain G.Adj) (hA : ∃ a ∈ A, l.head? = some a)
    (hB : ∃ b ∈ B, l.getLast? = some b) : ∃ z ∈ l, z ∈ S := by
  obtain ⟨l', hnd, hch', hhd, hlast, hsub⟩ := erase_loops l hch
  obtain ⟨z, hz, hzS⟩ := hS l' ⟨hnd, hch', by rw [hhd]; exact hA, by rw [hlast]; exact hB⟩
  exact ⟨z, hsub z hz, hzS⟩
lemma abp_mono {H : SimpleGraph V} (hle : H ≤ G) {A B : Finset V} {l : List V}
    (h : (List.Nodup l ∧ List.IsChain H.Adj l ∧ (∃ zZa ∈ (A : Finset _), List.head? l = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? l = some zZb))) : (List.Nodup l ∧ List.IsChain G.Adj l ∧ (∃ zZa ∈ (A : Finset _), List.head? l = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? l = some zZb)) :=
  ⟨h.1, h.2.1.imp (fun _ _ h => hle h), h.2.2⟩
lemma abp_reverse {A B : Finset V} {l : List V} (h : (List.Nodup l ∧ List.IsChain G.Adj l ∧ (∃ zZa ∈ (A : Finset _), List.head? l = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? l = some zZb))) : (List.Nodup l.reverse ∧ List.IsChain G.Adj l.reverse ∧ (∃ zZa ∈ (B : Finset _), List.head? l.reverse = some zZa) ∧ (∃ zZb ∈ (A : Finset _), List.getLast? l.reverse = some zZb)) := by
  obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := h
  exact ⟨List.nodup_reverse.mpr hnd, List.isChain_reverse.mpr (hch.imp fun _ _ h => h.symm),
    ⟨b, hb, by simpa using hlb⟩, ⟨a, ha, by simpa using hha⟩⟩
lemma sep_reverse {A B S : Finset V} (h : (∀ zZl, (List.Nodup zZl ∧ List.IsChain G.Adj zZl ∧ (∃ zZa ∈ (A : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (S : Finset _))) : (∀ zZl, (List.Nodup zZl ∧ List.IsChain G.Adj zZl ∧ (∃ zZa ∈ (B : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (A : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (S : Finset _)) := fun l hl => by
  obtain ⟨z, hz, hzS⟩ := h l.reverse (abp_reverse hl)
  exact ⟨z, List.mem_reverse.mp hz, hzS⟩
lemma exists_bad {R R' : V → V → Prop} : ∀ l : List V, l.IsChain R → ¬ l.IsChain R' →
    ∃ p u v q, l = p ++ u :: v :: q ∧ R u v ∧ ¬ R' u v
  | [], _, h' => absurd List.isChain_nil h'
  | [a], _, h' => absurd (List.isChain_singleton a) h'
  | a :: b :: t, h, h' => by
    rw [List.isChain_cons_cons] at h
    by_cases hab : R' a b
    · have : ¬ (b :: t).IsChain R' := fun hc => h' (List.isChain_cons_cons.mpr ⟨hab, hc⟩)
      obtain ⟨p, u, v, q, hl, h1, h2⟩ := exists_bad (b :: t) h.2 this
      exact ⟨a :: p, u, v, q, by rw [hl]; rfl, h1, h2⟩
    · exact ⟨[], a, b, t, rfl, h.1, hab⟩
lemma chain_del {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {l : List V} (hl : l.IsChain G.Adj) (hy : y ∉ l ∨ x ∉ l) : l.IsChain H.Adj :=
  hl.imp_of_mem_imp fun u v hu hv huv => (hH u v).mpr ⟨huv, fun he => by
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> tauto⟩
lemma nodup_aux {p q : List V} {a b : V} (h : (p ++ a :: b :: q).Nodup) : b ∉ p ++ [a] := by
  intro hb
  rw [List.nodup_append] at h
  rcases List.mem_append.mp hb with hb | hb
  · exact h.2.2 b hb b (by simp) rfl
  · have := List.nodup_cons.mp h.2.1
    simp at hb; subst hb; exact this.1 (by simp)
lemma nodup_aux2 {p q : List V} {a b : V} (h : (p ++ a :: b :: q).Nodup) : a ∉ b :: q :=
  (List.nodup_cons.mp (List.nodup_append.mp h).2.1).1
lemma abp_of_prefix {A B : Finset V} {m l : List V} (hp : m <+: l) (hnd : l.Nodup)
    (hA : ∃ a ∈ A, l.head? = some a) (hch : m.IsChain G.Adj)
    (hB : ∃ b ∈ B, m.getLast? = some b) : (List.Nodup m ∧ List.IsChain G.Adj m ∧ (∃ zZa ∈ (A : Finset _), List.head? m = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? m = some zZb)) := by
  refine ⟨hnd.sublist hp.sublist, hch, ?_, hB⟩
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨b, -, hb⟩ := hB
  obtain ⟨a, ha, hha⟩ := hA
  cases m with
  | nil => simp at hb
  | cons c m => exact ⟨a, ha, by simpa using hha⟩
lemma sep_last {A X : Finset V} : (∀ zZl, (List.Nodup zZl ∧ List.IsChain G.Adj zZl ∧ (∃ zZa ∈ (A : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (X : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (X : Finset _)) := fun l hl => by
  obtain ⟨b, hb, hlb⟩ := hl.2.2.2
  exact ⟨b, List.mem_of_getLast? hlb, hb⟩
lemma sep_of_pre {H : SimpleGraph V} {A B X T : Finset V}
    (hpre : ∀ l, (List.Nodup l ∧ List.IsChain G.Adj l ∧ (∃ zZa ∈ (A : Finset _), List.head? l = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? l = some zZb)) → ∃ m, m <+: l ∧ (List.Nodup m ∧ List.IsChain H.Adj m ∧ (∃ zZa ∈ (A : Finset _), List.head? m = some zZa) ∧ (∃ zZb ∈ (X : Finset _), List.getLast? m = some zZb))) (hT : (∀ zZl, (List.Nodup zZl ∧ List.IsChain H.Adj zZl ∧ (∃ zZa ∈ (A : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (X : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (T : Finset _))) :
    (∀ zZl, (List.Nodup zZl ∧ List.IsChain G.Adj zZl ∧ (∃ zZa ∈ (A : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (T : Finset _)) := fun l hl => by
  obtain ⟨m, hm, hmX⟩ := hpre l hl
  obtain ⟨z, hz, hzT⟩ := hT m hmX
  exact ⟨z, hm.subset hz, hzT⟩
lemma sep_of_suf {H : SimpleGraph V} {A B Y T : Finset V}
    (hsuf : ∀ l, (List.Nodup l ∧ List.IsChain G.Adj l ∧ (∃ zZa ∈ (A : Finset _), List.head? l = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? l = some zZb)) → ∃ m, m <:+ l ∧ (List.Nodup m ∧ List.IsChain H.Adj m ∧ (∃ zZa ∈ (Y : Finset _), List.head? m = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? m = some zZb))) (hT : (∀ zZl, (List.Nodup zZl ∧ List.IsChain H.Adj zZl ∧ (∃ zZa ∈ (Y : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (T : Finset _))) :
    (∀ zZl, (List.Nodup zZl ∧ List.IsChain G.Adj zZl ∧ (∃ zZa ∈ (A : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (T : Finset _)) := fun l hl => by
  obtain ⟨m, hm, hmX⟩ := hsuf l hl
  obtain ⟨z, hz, hzT⟩ := hT m hmX
  exact ⟨z, hm.subset hz, hzT⟩
lemma exists_first (P : V → Prop) : ∀ l : List V, (∃ z ∈ l, P z) →
    ∃ l1 z l2, l = l1 ++ z :: l2 ∧ P z ∧ ∀ w ∈ l1, ¬ P w
  | [], h => by simp at h
  | a :: t, h => by
    by_cases ha : P a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · obtain ⟨z, hz, hPz⟩ := h
      have : ∃ z ∈ t, P z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hPz ha
        · exact ⟨z, hz, hPz⟩
      obtain ⟨l1, z', l2, rfl, h1, h2⟩ := exists_first P t this
      exact ⟨a :: l1, z', l2, rfl, h1, by simp [ha]; exact h2⟩
lemma exists_last (P : V → Prop) (l : List V) (h : ∃ z ∈ l, P z) :
    ∃ l1 z l2, l = l1 ++ z :: l2 ∧ P z ∧ ∀ w ∈ l2, ¬ P w := by
  obtain ⟨l1, z, l2, hl, h1, h2⟩ := exists_first P l.reverse (by simpa using h)
  refine ⟨l2.reverse, z, l1.reverse, ?_, h1, by simpa using h2⟩
  rw [← List.reverse_reverse l, hl]; simp
lemma trim {A B : Finset V} {l : List V} (hl : (List.Nodup l ∧ List.IsChain G.Adj l ∧ (∃ zZa ∈ (A : Finset _), List.head? l = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? l = some zZb))) :
    ∃ l', (List.Nodup l' ∧ List.IsChain G.Adj l' ∧ (∃ zZa ∈ (A : Finset _), List.head? l' = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? l' = some zZb)) ∧ (∀ x ∈ l'.tail, x ∉ A) ∧ (∀ x ∈ l'.dropLast, x ∉ B) ∧
      ∀ x ∈ l', x ∈ l := by
  obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := hl
  obtain ⟨l1, b', l2, rfl, hb', hl1⟩ :=
    exists_first (· ∈ B) l ⟨b, List.mem_of_getLast? hlb, hb⟩
  have hmA : ∃ z ∈ l1 ++ [b'], z ∈ A := by
    refine ⟨a, ?_, ha⟩
    rcases l1 with _ | ⟨c, l1'⟩
    · simp at hha; simp [hha]
    · simp at hha; simp [hha]
  obtain ⟨m1, a', m2, hm, ha', hm2⟩ := exists_last (· ∈ A) (l1 ++ [b']) hmA
  have hL : l1 ++ b' :: l2 = m1 ++ (a' :: m2) ++ l2 := by
    rw [← hm]; simp
  have hinf : a' :: m2 <:+: l1 ++ b' :: l2 := ⟨m1, l2, hL.symm⟩
  refine ⟨a' :: m2, ⟨hnd.sublist hinf.sublist, chain_sub hch hinf, ⟨a', ha', rfl⟩,
    ⟨b', hb', ?_⟩⟩, hm2, ?_, fun z hz => hinf.subset hz⟩
  · rw [← getLast?_app_cons m1, ← hm]; simp
  · have : l1 = m1 ++ (a' :: m2).dropLast := by
      rw [← List.dropLast_append_cons, ← hm, List.dropLast_concat]
    intro z hz
    exact hl1 z (by rw [this]; exact List.mem_append_right _ hz)
lemma trim_family {A B : Finset V} {k : ℕ} {P : Fin k → List V} (hP : ∀ i, (List.Nodup ((P i)) ∧ List.IsChain G.Adj ((P i)) ∧ (∃ zZa ∈ (A : Finset _), List.head? ((P i)) = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? ((P i)) = some zZb)))
    (hd : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j) :
    ∃ P' : Fin k → List V, (∀ i, (List.Nodup ((P' i)) ∧ List.IsChain G.Adj ((P' i)) ∧ (∃ zZa ∈ (A : Finset _), List.head? ((P' i)) = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? ((P' i)) = some zZb)) ∧ (∀ x ∈ (P' i).tail, x ∉ A) ∧
        (∀ x ∈ (P' i).dropLast, x ∉ B)) ∧ ∀ i j, i ≠ j → ∀ x ∈ P' i, x ∉ P' j := by
  choose P' h1 h2 h3 h4 using fun i => trim (hP i)
  exact ⟨P', fun i => ⟨h1 i, h2 i, h3 i⟩,
    fun i j hij x hx hx' => hd i j hij x (h4 i x hx) (h4 j x hx')⟩
lemma base {A B : Finset V} {k : ℕ} (hE : ∀ u v, ¬ G.Adj u v)
    (hsep : ∀ S, (∀ zZl, (List.Nodup zZl ∧ List.IsChain G.Adj zZl ∧ (∃ zZa ∈ (A : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (S : Finset _)) → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, (List.Nodup ((P i)) ∧ List.IsChain G.Adj ((P i)) ∧ (∃ zZa ∈ (A : Finset _), List.head? ((P i)) = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? ((P i)) = some zZb))) ∧ ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  have hk : k ≤ (A ∩ B).card := hsep _ (fun l hl => by
    obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := hl
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hha
    cases t with
    | nil =>
      simp at hlb
      exact ⟨a, by simp, Finset.mem_inter.mpr ⟨ha, by rw [hlb]; exact hb⟩⟩
    | cons c t => exact absurd (List.isChain_cons_cons.mp hch).1 (hE a c))
  let e := (A ∩ B).equivFin.symm
  refine ⟨fun i => [(e (Fin.castLE hk i)).1], fun i => ⟨List.nodup_singleton _,
    List.isChain_singleton _, ⟨_, (Finset.mem_inter.mp (e _).2).1, rfl⟩,
    ⟨_, (Finset.mem_inter.mp (e _).2).2, rfl⟩⟩, ?_⟩
  intro i j hij x hx hx'
  simp only [List.mem_singleton] at hx hx'
  exact hij (Fin.castLE_injective hk (e.injective (Subtype.ext (hx.symm.trans hx'))))
lemma pre {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {A B S : Finset V} (hSH : (∀ zZl, (List.Nodup zZl ∧ List.IsChain H.Adj zZl ∧ (∃ zZa ∈ (A : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (S : Finset _))) {q : List V} (hq : (y :: q).IsChain H.Adj)
    (hqB : ∃ b ∈ B, (y :: q).getLast? = some b) (hqS : ∀ z ∈ y :: q, z ∉ S)
    {l : List V} (hl : (List.Nodup l ∧ List.IsChain G.Adj l ∧ (∃ zZa ∈ (A : Finset _), List.head? l = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? l = some zZb))) : ∃ m, m <+: l ∧ (List.Nodup m ∧ List.IsChain H.Adj m ∧ (∃ zZa ∈ (A : Finset _), List.head? m = some zZa) ∧ (∃ zZb ∈ (((insert x S)) : Finset _), List.getLast? m = some zZb)) := by
  obtain ⟨hnd, hch, hA, hB⟩ := hl
  have key : ∀ l1, l1 <+: l → l1.IsChain H.Adj → (∃ z ∈ l1, z ∈ S) →
      ∃ m, m <+: l ∧ (List.Nodup m ∧ List.IsChain H.Adj m ∧ (∃ zZa ∈ (A : Finset _), List.head? m = some zZa) ∧ (∃ zZb ∈ (((insert x S)) : Finset _), List.getLast? m = some zZb)) := by
    rintro l1 hp hc ⟨z, hz, hzS⟩
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hz
    have hp' : s ++ [z] <+: s ++ z :: t := ⟨t, by simp⟩
    exact ⟨s ++ [z], hp'.trans hp, abp_of_prefix (hp'.trans hp) hnd hA (chain_pre hc hp')
      ⟨z, Finset.mem_insert_of_mem hzS, by simp⟩⟩
  by_cases hl : l.IsChain H.Adj
  · exact key l (List.prefix_refl l) hl (sep_chain hSH hl hA hB)
  · obtain ⟨p, u, v, q', rfl, huv, hnuv⟩ := exists_bad l hch hl
    have he : s(u, v) = s(x, y) := by
      by_contra hne; exact hnuv ((hH u v).mpr ⟨huv, hne⟩)
    have hp : p ++ [u] <+: p ++ u :: v :: q' := ⟨v :: q', by simp⟩
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2
      exact ⟨p ++ [u], hp, abp_of_prefix hp hnd hA
        (chain_del hH (chain_pre hch hp) (Or.inl (nodup_aux hnd)))
        ⟨u, Finset.mem_insert_self _ _, by simp⟩⟩
    · subst h1 h2
      have hc : (p ++ [u]).IsChain H.Adj :=
        chain_del hH (chain_pre hch hp) (Or.inr (nodup_aux hnd))
      by_cases hm : ∃ z ∈ p ++ [u], z ∈ S
      · exact key _ hp hc hm
      · exfalso
        push_neg at hm
        obtain ⟨z, hz, hzS⟩ := sep_chain hSH (l := p ++ u :: q)
          (List.isChain_split.mpr ⟨hc, hq⟩) (by simpa using hA)
          (by rw [getLast?_app_cons]; exact hqB)
        rcases List.mem_append.mp hz with hz | hz
        · exact hm z (List.mem_append_left _ hz) hzS
        · exact hqS z hz hzS
lemma suf {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {A B S : Finset V} (hSH : (∀ zZl, (List.Nodup zZl ∧ List.IsChain H.Adj zZl ∧ (∃ zZa ∈ (A : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (S : Finset _))) {p : List V} (hp : (p ++ [x]).IsChain H.Adj)
    (hpA : ∃ a ∈ A, (p ++ [x]).head? = some a) (hpS : ∀ z ∈ p ++ [x], z ∉ S)
    {l : List V} (hl : (List.Nodup l ∧ List.IsChain G.Adj l ∧ (∃ zZa ∈ (A : Finset _), List.head? l = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? l = some zZb))) : ∃ m, m <:+ l ∧ (List.Nodup m ∧ List.IsChain H.Adj m ∧ (∃ zZa ∈ (((insert y S)) : Finset _), List.head? m = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? m = some zZb)) := by
  have hH' : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(y, x) := by
    intro u v; rw [Sym2.eq_swap (a := y)]; exact hH u v
  have e : x :: p.reverse = (p ++ [x]).reverse := by simp
  obtain ⟨m, hm, hmA⟩ := pre (x := y) (y := x) (q := p.reverse) hH' (sep_reverse hSH)
    (by rw [e]; exact List.isChain_reverse.mpr (hp.imp fun _ _ h => h.symm))
    (by rw [e, List.getLast?_reverse]; exact hpA)
    (fun z hz => hpS z (by rw [e] at hz; simp at hz ⊢; tauto)) (abp_reverse hl)
  exact ⟨m.reverse, List.reverse_prefix.mp (by simpa using hm), by simpa using abp_reverse hmA⟩
lemma mem_tail_of {c d : List V} {v z : V} (hz : z ∈ d) : z ∈ (c ++ v :: d).tail := by
  cases c <;> simp [hz]
lemma glue {H : SimpleGraph V} (hle : H ≤ G) {x y : V} (hxy : G.Adj x y) {A B S : Finset V}
    (hx : x ∉ S) (hy : y ∉ S) (hSH : (∀ zZl, (List.Nodup zZl ∧ List.IsChain H.Adj zZl ∧ (∃ zZa ∈ (A : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (S : Finset _))) {k : ℕ} (hk : S.card + 1 = k)
    {P Q : Fin k → List V}
    (hP : ∀ i, (List.Nodup ((P i)) ∧ List.IsChain H.Adj ((P i)) ∧ (∃ zZa ∈ (A : Finset _), List.head? ((P i)) = some zZa) ∧ (∃ zZb ∈ (((insert x S)) : Finset _), List.getLast? ((P i)) = some zZb)) ∧ ∀ z ∈ (P i).dropLast, z ∉ insert x S)
    (hPd : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    (hQ : ∀ j, (List.Nodup ((Q j)) ∧ List.IsChain H.Adj ((Q j)) ∧ (∃ zZa ∈ (((insert y S)) : Finset _), List.head? ((Q j)) = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? ((Q j)) = some zZb)) ∧ ∀ z ∈ (Q j).tail, z ∉ insert y S)
    (hQd : ∀ i j, i ≠ j → ∀ z ∈ Q i, z ∉ Q j) :
    ∃ R : Fin k → List V, (∀ i, (List.Nodup ((R i)) ∧ List.IsChain G.Adj ((R i)) ∧ (∃ zZa ∈ (A : Finset _), List.head? ((R i)) = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? ((R i)) = some zZb))) ∧ ∀ i j, i ≠ j → ∀ z ∈ R i, z ∉ R j := by
  have hxy' : x ≠ y := G.ne_of_adj hxy
  choose lt hltX hlt using fun i => (hP i).1.2.2.2
  choose hd hhdY hhd using fun j => (hQ j).1.2.2.1
  have hPdec : ∀ i, ∃ a, P i = a ++ [lt i] := fun i => List.getLast?_eq_some_iff.mp (hlt i)
  have hQdec : ∀ j, ∃ d, Q j = hd j :: d := fun j => List.head?_eq_some_iff.mp (hhd j)
  have hltmem : ∀ i, lt i ∈ P i := fun i => List.mem_of_getLast? (hlt i)
  have hhdmem : ∀ j, hd j ∈ Q j := fun j => List.mem_of_head? (hhd j)
  have hPS : ∀ i, ∀ z ∈ P i, z ∈ S → z = lt i := by
    intro i z hz hzS
    obtain ⟨a, ha⟩ := hPdec i
    rw [ha] at hz
    rcases List.mem_append.mp hz with h | h
    · exact absurd (Finset.mem_insert_of_mem hzS)
        ((hP i).2 z (by rw [ha, List.dropLast_concat]; exact h))
    · simpa using h
  have hQS : ∀ j, ∀ z ∈ Q j, z ∈ S → z = hd j := by
    intro j z hz hzS
    obtain ⟨d, hd'⟩ := hQdec j
    rw [hd'] at hz
    rcases List.mem_cons.mp hz with h | h
    · exact h
    · exact absurd (Finset.mem_insert_of_mem hzS) ((hQ j).2 z (by rw [hd']; exact h))
  have meet : ∀ i j, ∀ v ∈ P i, v ∈ Q j → v ∈ S := by
    intro i j v hvP hvQ
    by_contra hvS
    obtain ⟨a, b, hab⟩ := List.append_of_mem hvP
    obtain ⟨c, d, hcd⟩ := List.append_of_mem hvQ
    have h1 : (a ++ [v]).IsChain H.Adj := chain_pre (hP i).1.2.1 ⟨b, by rw [hab]; simp⟩
    have h2 : (v :: d).IsChain H.Adj := (hQ j).1.2.1.suffix ⟨c, hcd.symm⟩
    obtain ⟨a0, ha0, hha0⟩ := (hP i).1.2.2.1
    obtain ⟨b0, hb0, hlb0⟩ := (hQ j).1.2.2.2
    obtain ⟨z, hz, hzS⟩ := sep_chain hSH (List.isChain_split.mpr ⟨h1, h2⟩)
      ⟨a0, ha0, by rw [hab] at hha0; simpa using hha0⟩
      ⟨b0, hb0, by rw [hcd, getLast?_app_cons] at hlb0; rw [getLast?_app_cons]; exact hlb0⟩
    rcases List.mem_append.mp hz with hz | hz
    · exact (hP i).2 z (by rw [hab, List.dropLast_append_cons]; exact List.mem_append_left _ hz)
        (Finset.mem_insert_of_mem hzS)
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact hvS hzS
      · exact (hQ j).2 z (by rw [hcd]; exact mem_tail_of hz) (Finset.mem_insert_of_mem hzS)
  have hdinj : Function.Injective hd := by
    intro j j' h
    by_contra hne
    exact hQd j j' hne (hd j) (hhdmem j) (h ▸ hhdmem j')
  have hY : (insert y S).card = k := by rw [Finset.card_insert_of_notMem hy, hk]
  have hsurj : ∀ w ∈ insert y S, ∃ j, hd j = w := by
    have himg : Finset.univ.image hd = insert y S := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
        exact hhdY j
      · rw [Finset.card_image_of_injective _ hdinj, Finset.card_univ, Fintype.card_fin, hY]
    intro w hw
    rw [← himg] at hw
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hw
    exact ⟨j, hj⟩
  obtain ⟨f, hf⟩ : ∃ f : V → V, f = fun v => if v = x then y else v := ⟨_, rfl⟩
  have hfx : f x = y := by simp [hf]
  have hfS : ∀ v, v ≠ x → f v = v := by intro v hv; simp [hf, hv]
  have hltS : ∀ i, lt i ≠ x → lt i ∈ S := fun i h =>
    (Finset.mem_insert.mp (hltX i)).resolve_left h
  have hfY : ∀ i, f (lt i) ∈ insert y S := by
    intro i
    by_cases h : lt i = x
    · rw [h, hfx]; exact Finset.mem_insert_self _ _
    · rw [hfS _ h]; exact Finset.mem_insert_of_mem (hltS i h)
  choose σ hσ using fun i => hsurj _ (hfY i)
  have hσinj : Function.Injective σ := by
    intro i i' h
    have h1 : f (lt i) = f (lt i') := by rw [← hσ i, ← hσ i', h]
    have h2 : lt i = lt i' := by
      by_cases ha : lt i = x <;> by_cases hb : lt i' = x
      · rw [ha, hb]
      · rw [ha, hfx, hfS _ hb] at h1; exact absurd (h1 ▸ hltS i' hb) hy
      · rw [hb, hfx, hfS _ ha] at h1; exact absurd (h1.symm ▸ hltS i ha) hy
      · rwa [hfS _ ha, hfS _ hb] at h1
    by_contra hne
    exact hPd i i' hne _ (hltmem i) (h2 ▸ hltmem i')
  obtain ⟨R, hR⟩ : ∃ R : Fin k → List V, R = fun i =>
      if lt i = x then P i ++ Q (σ i) else P i ++ (Q (σ i)).tail := ⟨_, rfl⟩
  have memR : ∀ i z, z ∈ R i → z ∈ P i ∨ z ∈ Q (σ i) := by
    intro i z hz
    rw [hR] at hz
    simp only at hz
    split_ifs at hz
    · exact List.mem_append.mp hz
    · rcases List.mem_append.mp hz with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_of_mem_tail h)
  have hRabp : ∀ i, (List.Nodup ((R i)) ∧ List.IsChain G.Adj ((R i)) ∧ (∃ zZa ∈ (A : Finset _), List.head? ((R i)) = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? ((R i)) = some zZb)) := by
    intro i
    obtain ⟨a, ha⟩ := hPdec i
    obtain ⟨d, hd'⟩ := hQdec (σ i)
    have hPch : (P i).IsChain G.Adj := (hP i).1.2.1.imp fun _ _ h => hle h
    have hQch : (Q (σ i)).IsChain G.Adj := (hQ (σ i)).1.2.1.imp fun _ _ h => hle h
    have hPnd := (hP i).1.1
    have hQnd := (hQ (σ i)).1.1
    obtain ⟨a0, ha0, hha0⟩ := (hP i).1.2.2.1
    obtain ⟨b0, hb0, hlb0⟩ := (hQ (σ i)).1.2.2.2
    rw [ha] at hPch hPnd hha0
    rw [hd'] at hQch hQnd hlb0
    by_cases hx' : lt i = x
    · have hdy : hd (σ i) = y := by rw [hσ i, hx', hfx]
      have hRi : R i = a ++ [lt i] ++ hd (σ i) :: d := by
        rw [hR]; simp only [if_pos hx']; rw [ha, hd']
      rw [hRi]
      refine ⟨?_, ?_, ⟨a0, ha0, by simpa using hha0⟩,
        ⟨b0, hb0, by rw [getLast?_app_cons]; exact hlb0⟩⟩
      · rw [List.nodup_append]
        refine ⟨hPnd, hQnd, ?_⟩
        rintro z hz z' hz' rfl
        have hzS := meet i (σ i) z (by rw [ha]; exact hz) (by rw [hd']; exact hz')
        have := hPS i z (by rw [ha]; exact hz) hzS
        exact hx (by rw [← hx', ← this]; exact hzS)
      · refine hPch.append hQch ?_
        intro u hu w hw
        simp at hu hw
        rw [← hu, ← hw, hx', hdy]; exact hxy
    · have hdl : hd (σ i) = lt i := by rw [hσ i, hfS _ hx']
      have hRi : R i = a ++ lt i :: d := by
        rw [hR]; simp only [if_neg hx']; rw [ha, hd', hdl]; simp
      rw [hdl] at hQch hQnd hlb0
      rw [hRi]
      refine ⟨?_, List.isChain_split.mpr ⟨hPch, hQch⟩, ⟨a0, ha0, by simpa using hha0⟩,
        ⟨b0, hb0, by rw [getLast?_app_cons]; exact hlb0⟩⟩
      have e : a ++ lt i :: d = (a ++ [lt i]) ++ d := by simp
      rw [e, List.nodup_append]
      refine ⟨hPnd, (List.nodup_cons.mp hQnd).2, ?_⟩
      rintro z hz z' hz' rfl
      have hzQ : z ∈ Q (σ i) := by rw [hd', hdl]; exact List.mem_cons_of_mem _ hz'
      have hzS := meet i (σ i) z (by rw [ha]; exact hz) hzQ
      have := hQS (σ i) z hzQ hzS
      rw [hdl] at this
      exact (List.nodup_cons.mp hQnd).1 (this ▸ hz')
  refine ⟨R, hRabp, ?_⟩
  have cross : ∀ i i', i ≠ i' → ∀ z ∈ P i, z ∉ Q (σ i') := by
    intro i i' hii' z h1 h2
    have hzS := meet i (σ i') z h1 h2
    have e1 := hPS i z h1 hzS
    have e2 := hQS (σ i') z h2 hzS
    have hne : lt i ≠ x := fun h => hx (by rw [← h, ← e1]; exact hzS)
    have : hd (σ i) = hd (σ i') := by rw [hσ i, hfS _ hne, ← e1, e2]
    exact hii' (hσinj (hdinj this))
  intro i i' hii' z hz hz'
  rcases memR i z hz with h1 | h1 <;> rcases memR i' z hz' with h2 | h2
  · exact hPd i i' hii' z h1 h2
  · exact cross i i' hii' z h1 h2
  · exact cross i' i (Ne.symm hii') z h2 h1
  · exact hQd (σ i) (σ i') (fun h => hii' (hσinj h)) z h1 h2
lemma step {H : SimpleGraph V} {x y : V} (hle : H ≤ G) (hxy : G.Adj x y)
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    (ih : ∀ (A B : Finset V) (k : ℕ), (∀ S, (∀ zZl, (List.Nodup zZl ∧ List.IsChain H.Adj zZl ∧ (∃ zZa ∈ (A : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (S : Finset _)) → k ≤ S.card) →
      ∃ P : Fin k → List V, (∀ i, (List.Nodup ((P i)) ∧ List.IsChain H.Adj ((P i)) ∧ (∃ zZa ∈ (A : Finset _), List.head? ((P i)) = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? ((P i)) = some zZb))) ∧ ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    {A B : Finset V} {k : ℕ} (hsep : ∀ S, (∀ zZl, (List.Nodup zZl ∧ List.IsChain G.Adj zZl ∧ (∃ zZa ∈ (A : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (S : Finset _)) → k ≤ S.card)
    {S : Finset V} (hSH : (∀ zZl, (List.Nodup zZl ∧ List.IsChain H.Adj zZl ∧ (∃ zZa ∈ (A : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (S : Finset _))) (hSk : S.card < k)
    {p q : List V} (hl0 : (List.Nodup ((p ++ x :: y :: q)) ∧ List.IsChain G.Adj ((p ++ x :: y :: q)) ∧ (∃ zZa ∈ (A : Finset _), List.head? ((p ++ x :: y :: q)) = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? ((p ++ x :: y :: q)) = some zZb))) (hav : ∀ z ∈ p ++ x :: y :: q, z ∉ S) :
    ∃ P : Fin k → List V, (∀ i, (List.Nodup ((P i)) ∧ List.IsChain G.Adj ((P i)) ∧ (∃ zZa ∈ (A : Finset _), List.head? ((P i)) = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? ((P i)) = some zZb))) ∧ ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j := by
  obtain ⟨hnd, hch, hA, hB⟩ := hl0
  have hx : x ∉ S := hav x (by simp)
  have hy : y ∉ S := hav y (by simp)
  have hp : p ++ [x] <+: p ++ x :: y :: q := ⟨y :: q, by simp⟩
  have hs : y :: q <:+ p ++ x :: y :: q := ⟨p ++ [x], by simp⟩
  have hpch : (p ++ [x]).IsChain H.Adj :=
    chain_del hH (chain_pre hch hp) (Or.inl (nodup_aux hnd))
  have hqch : (y :: q).IsChain H.Adj :=
    chain_del hH (hch.suffix hs) (Or.inr (nodup_aux2 hnd))
  have hpre : ∀ l, (List.Nodup l ∧ List.IsChain G.Adj l ∧ (∃ zZa ∈ (A : Finset _), List.head? l = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? l = some zZb)) → ∃ m, m <+: l ∧ (List.Nodup m ∧ List.IsChain H.Adj m ∧ (∃ zZa ∈ (A : Finset _), List.head? m = some zZa) ∧ (∃ zZb ∈ (((insert x S)) : Finset _), List.getLast? m = some zZb)) := fun l hl =>
    pre hH hSH hqch (by rw [← getLast?_app_cons p]; simpa using hB)
      (fun z hz => hav z (by simp at hz ⊢; tauto)) hl
  have hsuf : ∀ l, (List.Nodup l ∧ List.IsChain G.Adj l ∧ (∃ zZa ∈ (A : Finset _), List.head? l = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? l = some zZb)) → ∃ m, m <:+ l ∧ (List.Nodup m ∧ List.IsChain H.Adj m ∧ (∃ zZa ∈ (((insert y S)) : Finset _), List.head? m = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? m = some zZb)) := fun l hl =>
    suf hH hSH hpch (by simpa using hA) (fun z hz => hav z (by simp at hz ⊢; tauto)) hl
  have hXk : k ≤ (insert x S).card := hsep _ (sep_of_pre hpre sep_last)
  have hk : S.card + 1 = k := by rw [Finset.card_insert_of_notMem hx] at hXk; omega
  obtain ⟨P, hP, hPd⟩ := ih A (insert x S) k (fun T hT => hsep T (sep_of_pre hpre hT))
  obtain ⟨Q, hQ, hQd⟩ := ih (insert y S) B k (fun T hT => hsep T (sep_of_suf hsuf hT))
  obtain ⟨P', hP', hP'd⟩ := trim_family hP hPd
  obtain ⟨Q', hQ', hQ'd⟩ := trim_family hQ hQd
  exact glue hle hxy hx hy hSH hk (fun i => ⟨(hP' i).1, (hP' i).2.2⟩) hP'd
    (fun j => ⟨(hQ' j).1, (hQ' j).2.1⟩) hQ'd
theorem menger_aux (G : SimpleGraph V) : ∀ (A B : Finset V) (k : ℕ),
    (∀ S, (∀ zZl, (List.Nodup zZl ∧ List.IsChain G.Adj zZl ∧ (∃ zZa ∈ (A : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (S : Finset _)) → k ≤ S.card) →
    ∃ P : Fin k → List V, (∀ i, (List.Nodup ((P i)) ∧ List.IsChain G.Adj ((P i)) ∧ (∃ zZa ∈ (A : Finset _), List.head? ((P i)) = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? ((P i)) = some zZb))) ∧ ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  induction G using WellFoundedLT.induction with
  | _ G ih =>
  intro A B k hsep
  by_cases hE : ∃ x y, G.Adj x y
  swap
  · push_neg at hE; exact base hE hsep
  obtain ⟨x, y, hxy⟩ := hE
  obtain ⟨H, hHdef⟩ : ∃ H, H = G.deleteEdges {s(x, y)} := ⟨_, rfl⟩
  have hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y) := by
    intro u v; rw [hHdef, deleteEdges_adj]; simp
  have hle : H ≤ G := hHdef ▸ deleteEdges_le _
  have hlt : H < G := lt_of_le_of_ne hle (fun h => ((hH x y).mp (by rw [h]; exact hxy)).2 rfl)
  by_cases hc : ∀ S, (∀ zZl, (List.Nodup zZl ∧ List.IsChain H.Adj zZl ∧ (∃ zZa ∈ (A : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (S : Finset _)) → k ≤ S.card
  · obtain ⟨P, hP, hPd⟩ := ih H hlt A B k hc
    exact ⟨P, fun i => abp_mono hle (hP i), hPd⟩
  · push_neg at hc
    obtain ⟨S, hSH, hSk⟩ := hc
    have hnG : ¬ (∀ zZl, (List.Nodup zZl ∧ List.IsChain G.Adj zZl ∧ (∃ zZa ∈ (A : Finset _), List.head? zZl = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? zZl = some zZb)) → ∃ zZx ∈ zZl, zZx ∈ (S : Finset _)) := fun h => absurd (hsep S h) (by omega)
    simp only [not_forall, not_exists, not_and] at hnG
    obtain ⟨l0, hl0, hav⟩ := hnG
    have hnH : ¬ l0.IsChain H.Adj := fun hc => by
      obtain ⟨z, hz, hzS⟩ := hSH l0 ⟨hl0.1, hc, hl0.2.2⟩; exact hav z hz hzS
    obtain ⟨p, u, v, q, rfl, huv, hnuv⟩ := exists_bad l0 hl0.2.1 hnH
    have he : s(u, v) = s(x, y) := by
      by_contra hne; exact hnuv ((hH u v).mpr ⟨huv, hne⟩)
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hl0 hav
    · exact step hle hxy hH (ih H hlt) hsep hSH hSk hl0 hav
    · exact step hle hxy.symm (fun a b => by rw [hH a b, Sym2.eq_swap (a := x) (b := y)])
        (ih H hlt) hsep hSH hSk hl0 hav
theorem menger [DecidableRel G.Adj] (A B : Finset V) (k : ℕ)
    (hsep : ∀ S : Finset V, (∀ l, (List.Nodup l ∧ List.IsChain G.Adj l ∧ (∃ zZa ∈ (A : Finset _), List.head? l = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? l = some zZb)) → ∃ x ∈ l, x ∈ S) → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, (List.Nodup ((P i)) ∧ List.IsChain G.Adj ((P i)) ∧ (∃ zZa ∈ (A : Finset _), List.head? ((P i)) = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? ((P i)) = some zZb))) ∧
      ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  exact menger_aux G A B k hsep
theorem menger_trim [DecidableRel G.Adj] (A B : Finset V) (k : ℕ)
    (hsep : ∀ S : Finset V, (∀ l, (List.Nodup l ∧ List.IsChain G.Adj l ∧ (∃ zZa ∈ (A : Finset _), List.head? l = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? l = some zZb)) → ∃ x ∈ l, x ∈ S) → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, (List.Nodup ((P i)) ∧ List.IsChain G.Adj ((P i)) ∧ (∃ zZa ∈ (A : Finset _), List.head? ((P i)) = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? ((P i)) = some zZb)) ∧ (∀ x ∈ (P i).tail, x ∉ A) ∧
        (∀ x ∈ (P i).dropLast, x ∉ B)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  obtain ⟨P, hP, hPd⟩ := menger A B k hsep
  exact trim_family hP hPd
end OMA.BondyK

namespace Q36
open SimpleGraph

section EdgeMenger
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma edges_isChain : ∀ {u v : V} (p : G.Walk u v), p.edges.Nodup →
    p.edges.IsChain (fun e f : Sym2 V => e ≠ f ∧ ∃ x, x ∈ e ∧ x ∈ f)
  | _, _, .nil, _ => by simp
  | _, _, .cons _ .nil, _ => by simp
  | _, _, .cons (v := v) h (.cons (v := w) h' q), hn => by
    simp only [Walk.edges_cons] at hn ⊢
    refine List.IsChain.cons_cons ⟨?_, v, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩ ?_
    · intro he; rw [List.nodup_cons] at hn; exact hn.1 (he ▸ List.mem_cons_self)
    · have := edges_isChain (.cons h' q) (by simpa using (List.nodup_cons.mp hn).2)
      simpa using this

lemma walk_of_chain : ∀ (l : List (Sym2 V)) (w t : V) (e₀ : Sym2 V),
    (∀ e ∈ e₀ :: l, e ∈ G.edgeSet) →
    (e₀ :: l).IsChain (fun e f : Sym2 V => ∃ x, x ∈ e ∧ x ∈ f) →
    w ∈ e₀ → t ∈ (e₀ :: l).getLast (by simp) →
    ∃ p : G.Walk w t, ∀ e ∈ p.edges, e ∈ e₀ :: l
  | [], w, t, e₀, hE, _, hw, ht => by
    simp only [List.getLast_singleton] at ht
    by_cases hwt : w = t
    · subst hwt; exact ⟨.nil, by simp⟩
    · have he : e₀ = s(w, t) := (Sym2.mem_and_mem_iff hwt).mp ⟨hw, ht⟩
      have hadj : G.Adj w t := by
        have := hE e₀ (by simp); rw [he] at this; exact this
      exact ⟨.cons hadj .nil, by simp [he]⟩
  | f :: l, w, t, e₀, hE, hc, hw, ht => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨⟨x, hx0, hxf⟩, hc'⟩ := hc
    have hE' : ∀ e ∈ f :: l, e ∈ G.edgeSet := fun e he => hE e (List.mem_cons_of_mem _ he)
    have ht' : t ∈ (f :: l).getLast (by simp) := by
      rwa [List.getLast_cons (by simp)] at ht
    by_cases hwf : w ∈ f
    · obtain ⟨p, hp⟩ := walk_of_chain l w t f hE' hc' hwf ht'
      exact ⟨p, fun e he => List.mem_cons_of_mem _ (hp e he)⟩
    · have hxw : w ≠ x := fun h => hwf (h ▸ hxf)
      obtain ⟨p, hp⟩ := walk_of_chain l x t f hE' hc' hxf ht'
      have he : e₀ = s(w, x) := (Sym2.mem_and_mem_iff hxw).mp ⟨hw, hx0⟩
      have hadj : G.Adj w x := by
        have := hE e₀ (by simp); rw [he] at this; exact this
      refine ⟨.cons hadj p, fun e he' => ?_⟩
      simp only [Walk.edges_cons, List.mem_cons] at he'
      rcases he' with rfl | h
      · rw [he]; simp
      · exact List.mem_cons_of_mem _ (hp e h)

lemma start_mem_head : ∀ {u v : V} (p : G.Walk u v) (e : Sym2 V), p.edges.head? = some e → u ∈ e
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons _ _, e, h => by simp at h; rw [← h]; exact Sym2.mem_mk_left _ _

lemma end_mem_last {u v : V} (p : G.Walk u v) (e : Sym2 V) (h : p.edges.getLast? = some e) :
    v ∈ e := by
  apply start_mem_head p.reverse
  rw [Walk.edges_reverse, List.head?_reverse, h]

variable [DecidableRel G.Adj]

theorem edge_menger (X Y : Finset V) (hXY : Disjoint X Y) (k : ℕ)
    (hcut : ∀ F : Finset (Sym2 V),
      (∀ x ∈ X, ∀ y ∈ Y, ¬ (G.deleteEdges (F : Set (Sym2 V))).Reachable x y) → k ≤ F.card) :
    ∃ (a b : Fin k → V) (p : ∀ i, G.Walk (a i) (b i)),
      (∀ i, a i ∈ X ∧ b i ∈ Y ∧ (p i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ e ∈ (p i).edges, e ∉ (p j).edges := by
  classical
  let L := G.lineGraph
  let A : Finset G.edgeSet := Finset.univ.filter (fun e => ∃ x ∈ X, x ∈ (e : Sym2 V))
  let B : Finset G.edgeSet := Finset.univ.filter (fun e => ∃ y ∈ Y, y ∈ (e : Sym2 V))
  have hsep : ∀ S : Finset G.edgeSet, (∀ l, (List.Nodup l ∧ List.IsChain L.Adj l ∧ (∃ zZa ∈ (A : Finset _), List.head? l = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? l = some zZb)) → ∃ x ∈ l, x ∈ S) →
      k ≤ S.card := by
    intro S hS
    let F : Finset (Sym2 V) := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hF : F.card = S.card := Finset.card_map _
    rw [← hF]
    apply hcut
    intro x hx y hy hr
    obtain ⟨q⟩ := hr
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hXY hx (h ▸ hy)
    let p : G.Walk x y := q.bypass.mapLe (G.deleteEdges_le _)
    have hpP : p.IsPath := (Walk.mapLe_isPath _).mpr q.bypass_isPath
    have hpE : ∀ e ∈ p.edges, e ∈ G.edgeSet ∧ e ∉ F := by
      intro e he
      rw [Walk.edges_mapLe_eq_edges] at he
      have := q.bypass.edges_subset_edgeSet he
      rw [edgeSet_deleteEdges] at this
      exact ⟨this.1, fun h => this.2 (by simpa using h)⟩
    let l : List G.edgeSet := p.edges.pmap Subtype.mk (fun e he => (hpE e he).1)
    have hne : p.edges ≠ [] := by
      intro h; exact hxy (Walk.eq_of_length_eq_zero (by rw [← Walk.length_edges, h]; rfl))
    have hmap : l.map Subtype.val = p.edges := by simp [l, List.map_pmap]
    have hl : (List.Nodup l ∧ List.IsChain L.Adj l ∧ (∃ zZa ∈ (A : Finset _), List.head? l = some zZa) ∧ (∃ zZb ∈ (B : Finset _), List.getLast? l = some zZb)) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact List.Nodup.pmap (fun _ _ _ _ h => by simpa using h) hpP.isTrail.edges_nodup
      · have hc := edges_isChain p hpP.isTrail.edges_nodup
        refine List.isChain_pmap_of_isChain ?_ hc _
        intro e f _ _ hef
        rw [SimpleGraph.lineGraph_adj_iff_exists]
        exact ⟨fun h => hef.1 (by simpa using h), hef.2⟩
      · cases h1 : l.head? with
        | none => exact absurd (by simpa [hmap] using congrArg (List.map Subtype.val) (List.head?_eq_none_iff.mp h1)) hne
        | some a =>
          refine ⟨a, ?_, rfl⟩
          have h2 : p.edges.head? = some a.val := by rw [← hmap, List.head?_map, h1]; rfl
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨x, hx, start_mem_head p _ h2⟩
      · cases h1 : l.getLast? with
        | none => exact absurd (by simpa [hmap] using congrArg (List.map Subtype.val) (List.getLast?_eq_none_iff.mp h1)) hne
        | some a =>
          refine ⟨a, ?_, rfl⟩
          have h2 : p.edges.getLast? = some a.val := by rw [← hmap, List.getLast?_map, h1]; rfl
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨y, hy, end_mem_last p _ h2⟩
    obtain ⟨z, hzl, hzS⟩ := hS l hl
    have hzp : (z : Sym2 V) ∈ p.edges := by
      simp only [l, List.mem_pmap] at hzl
      obtain ⟨e, he, rfl⟩ := hzl; exact he
    exact (hpE _ hzp).2 (Finset.mem_map_of_mem _ hzS)
  obtain ⟨P, hP, hPd⟩ := OMA.BondyK.menger (G := L) A B k hsep
  have key : ∀ i, ∃ (x y : V) (q : G.Walk x y), x ∈ X ∧ y ∈ Y ∧ q.IsPath ∧
      ∀ e ∈ q.edges, ∃ f ∈ P i, (f : Sym2 V) = e := by
    intro i
    obtain ⟨_, hch, ⟨a, haA, hha⟩, ⟨b, hbB, hlb⟩⟩ := hP i
    generalize P i = Q at hch hha hlb ⊢
    cases Q with
    | nil => simp at hha
    | cons e0 rest =>
      simp only [List.head?_cons, Option.some.injEq] at hha
      subst hha
      rw [List.getLast?_eq_getLast (by simp), Option.some.injEq] at hlb
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at haA hbB
      obtain ⟨x, hx, hxa⟩ := haA
      obtain ⟨y, hy, hyb⟩ := hbB
      have hc : (e0.val :: rest.map Subtype.val).IsChain
          (fun e f : Sym2 V => ∃ x, x ∈ e ∧ x ∈ f) := by
        have := List.isChain_map (f := Subtype.val) (R := fun e f : Sym2 V => ∃ x, x ∈ e ∧ x ∈ f)
          (l := e0 :: rest)
        rw [List.map_cons] at this
        rw [this]
        refine hch.imp ?_
        intro e f hef
        rw [SimpleGraph.lineGraph_adj_iff_exists] at hef
        exact hef.2
      have hyl : y ∈ (e0.val :: rest.map Subtype.val).getLast (by simp) := by
        have : (e0.val :: rest.map Subtype.val) = (e0 :: rest).map Subtype.val := by simp
        rw [List.getLast_congr _ (by simp) this, List.getLast_map, hlb]; exact hyb
      obtain ⟨q, hq⟩ := walk_of_chain (G := G) (rest.map Subtype.val) x y e0.val
        (by
          intro e he
          simp only [List.mem_cons, List.mem_map] at he
          rcases he with rfl | ⟨f, _, rfl⟩
          · exact e0.2
          · exact f.2) hc hxa hyl
      refine ⟨x, y, q.bypass, hx, hy, q.bypass_isPath, fun e he => ?_⟩
      have := hq e (q.edges_bypass_subset_edges he)
      simp only [List.mem_cons, List.mem_map] at this
      rcases this with rfl | ⟨f, hf, rfl⟩
      · exact ⟨e0, List.mem_cons_self, rfl⟩
      · exact ⟨f, List.mem_cons_of_mem _ hf, rfl⟩
  choose x y q hq using key
  refine ⟨x, y, q, fun i => ⟨(hq i).1, (hq i).2.1, (hq i).2.2.1⟩, ?_⟩
  intro i j hij e hei hej
  obtain ⟨f, hf, rfl⟩ := (hq i).2.2.2 e hei
  obtain ⟨g, hg, hge⟩ := (hq j).2.2.2 _ hej
  have : g = f := Subtype.ext hge
  subst this
  exact hPd i j hij g hf hg

end EdgeMenger
end Q36

namespace Q36
open SimpleGraph
section EdgeMenger2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem edge_menger_st {s t : V} (hst : s ≠ t) {k : ℕ} (h : G.IsEdgeReachable k s t) :
    ∃ p : Fin k → G.Walk s t, (∀ i, (p i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ e ∈ (p i).edges, e ∉ (p j).edges := by
  obtain ⟨a, b, p, hp, hd⟩ := edge_menger (G := G) {s} {t} (by simpa using hst) k (by
    intro F hF
    by_contra hlt
    push_neg at hlt
    exact hF s (by simp) t (by simp) (h (by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hlt)))
  have ha : ∀ i, a i = s := fun i => by simpa using (hp i).1
  have hb : ∀ i, b i = t := fun i => by simpa using (hp i).2.1
  refine ⟨fun i => (p i).copy (ha i) (hb i), fun i => ?_, fun i j hij e hi hj => ?_⟩
  · rw [Walk.isPath_copy]; exact (hp i).2.2
  · rw [Walk.edges_copy] at hi hj; exact hd i j hij e hi hj

end EdgeMenger2
end Q36

namespace Q36
open SimpleGraph
section Cut
variable {V : Type*} {G : SimpleGraph V}


lemma mem_cutE {Z : Set V} {x y : V} (h : G.Adj x y) (hx : x ∈ Z) (hy : y ∉ Z) :
    s(x, y) ∈ {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} := ⟨h, x, y, rfl, hx, hy⟩

lemma cutE_compl (Z : Set V) : {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Zᶜ : Set _) ∧ zZy ∉ (Zᶜ : Set _)} = {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} := by
  ext e; constructor
  · rintro ⟨he, x, y, rfl, hx, hy⟩
    exact ⟨he, y, x, Sym2.eq_swap, not_not.mp hy, hx⟩
  · rintro ⟨he, x, y, rfl, hx, hy⟩
    exact ⟨he, y, x, Sym2.eq_swap, hy, not_not.mpr hx⟩

lemma reach_or_cut (F : Set (Sym2 V)) (s t : V) :
    (G.deleteEdges F).Reachable s t ∨ ∃ Z : Set V, s ∈ Z ∧ t ∉ Z ∧ {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ⊆ F := by
  by_cases h : (G.deleteEdges F).Reachable s t
  · exact Or.inl h
  refine Or.inr ⟨{v | (G.deleteEdges F).Reachable s v}, Reachable.refl _, h, ?_⟩
  rintro e ⟨he, x, y, rfl, hx, hy⟩
  by_contra hF
  exact hy (hx.trans (Adj.reachable (by rw [deleteEdges_adj]; exact ⟨he, hF⟩)))

lemma walk_meets_cut {u v : V} (p : G.Walk u v) {Z : Set V} (hu : u ∈ Z) (hv : v ∉ Z) :
    ∃ e ∈ p.edges, e ∈ {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} := by
  obtain ⟨d, hd, h1, h2⟩ := p.exists_boundary_dart Z hu hv
  exact ⟨d.edge, List.mem_map_of_mem (f := Dart.edge) hd, d.adj, d.fst, d.snd, rfl, h1, h2⟩

lemma isEdgeReachable_iff_cut {k : ℕ} {s t : V} :
    G.IsEdgeReachable k s t ↔ ∀ Z : Set V, s ∈ Z → t ∉ Z → (k : ℕ∞) ≤ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard := by
  constructor
  · intro h Z hs ht
    by_contra hlt
    push Not at hlt
    obtain ⟨p⟩ := h hlt
    obtain ⟨e, he, hc⟩ := walk_meets_cut (p.mapLe (G.deleteEdges_le _)) hs ht
    rw [Walk.edges_mapLe_eq_edges] at he
    have := p.edges_subset_edgeSet he
    rw [edgeSet_deleteEdges] at this
    exact this.2 hc
  · intro h F hF
    rcases reach_or_cut (G := G) F s t with hr | ⟨Z, hs, ht, hZ⟩
    · exact hr
    · exact absurd (lt_of_le_of_lt ((h Z hs ht).trans (Set.encard_le_encard hZ)) hF) (lt_irrefl _)

lemma isEdgeConnected_iff_cut {k : ℕ} :
    G.IsEdgeConnected k ↔ ∀ Z : Set V, Z.Nonempty → Zᶜ.Nonempty → (k : ℕ∞) ≤ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard := by
  constructor
  · rintro h Z ⟨s, hs⟩ ⟨t, ht⟩
    exact isEdgeReachable_iff_cut.mp (h s t) Z hs ht
  · intro h s t
    exact isEdgeReachable_iff_cut.mpr fun Z hs ht => h Z ⟨s, hs⟩ ⟨t, ht⟩

end Cut
end Q36

namespace Q36
open SimpleGraph
section Assemble
variable {V : Type*} {G : SimpleGraph V}

lemma isTrail_append {u v w : V} {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsTrail)
    (hq : q.IsTrail) (hd : ∀ e ∈ p.edges, e ∉ q.edges) : (p.append q).IsTrail := by
  rw [Walk.isTrail_def, Walk.edges_append, List.nodup_append]
  exact ⟨hp.edges_nodup, hq.edges_nodup, fun e he f hf h => hd e he (h ▸ hf)⟩

lemma support_append_tail {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).support.tail = p.support.tail ++ q.support.tail := by
  rw [Walk.support_append, List.tail_append_of_ne_nil (by simp)]

lemma pair_sublist_support {u v : V} (h : u ≠ v) (p : G.Walk u v) : [u, v].Sublist p.support := by
  rw [Walk.support_eq_cons]
  exact List.Sublist.cons₂ u (List.singleton_sublist.mpr (p.end_mem_tail_support_of_ne h))

theorem trail_of_three {a b c d : V} (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (P1 : G.Walk a b) (P2 : G.Walk b c) (P3 : G.Walk c d)
    (t1 : P1.IsTrail) (t2 : P2.IsTrail) (t3 : P3.IsTrail)
    (d12 : ∀ e ∈ P1.edges, e ∉ P2.edges) (d13 : ∀ e ∈ P1.edges, e ∉ P3.edges)
    (d23 : ∀ e ∈ P2.edges, e ∉ P3.edges) :
    ∃ w : G.Walk a d, w.IsTrail ∧ [a, b, c, d].Sublist w.support := by
  refine ⟨P1.append (P2.append P3), isTrail_append t1 (isTrail_append t2 t3 d23) ?_, ?_⟩
  · intro e he h
    rw [Walk.edges_append, List.mem_append] at h
    rcases h with h | h
    · exact d12 e he h
    · exact d13 e he h
  · rw [Walk.support_append, support_append_tail]
    have h1 := pair_sublist_support hab P1
    have h2 : [c].Sublist P2.support.tail := List.singleton_sublist.mpr (P2.end_mem_tail_support_of_ne hbc)
    have h3 : [d].Sublist P3.support.tail := List.singleton_sublist.mpr (P3.end_mem_tail_support_of_ne hcd)
    exact h1.append (h2.append h3)

end Assemble


theorem k3_of_S3 (h : (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsEdgeConnected 3 → ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → ∃ (P1 : G.Walk a b) (P2 : G.Walk b c) (P3 : G.Walk c d), P1.IsTrail ∧ P2.IsTrail ∧ P3.IsTrail ∧ (∀ e ∈ P1.edges, e ∉ P2.edges) ∧ (∀ e ∈ P1.edges, e ∉ P3.edges) ∧ (∀ e ∈ P2.edges, e ∉ P3.edges))) (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.IsEdgeConnected 3)
    (t : Fin 4 ↪ Fin n) :
    ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support := by
  have hne : ∀ i j : Fin 4, i ≠ j → t i ≠ t j := fun i j hij h => hij (t.injective h)
  obtain ⟨P1, P2, P3, t1, t2, t3, d12, d13, d23⟩ := h n G hG (t 0) (t 1) (t 2) (t 3)
    (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
    (hne _ _ (by decide)) (hne _ _ (by decide))
  obtain ⟨w, hw, hs⟩ := trail_of_three (hne _ _ (by decide)) (hne _ _ (by decide))
    (hne _ _ (by decide)) P1 P2 P3 t1 t2 t3 d12 d13 d23
  refine ⟨_, _, w, hw, ?_⟩
  simpa [List.ofFn_succ] using hs

end Q36

namespace Q36
open SimpleGraph
section Contr
variable {V : Type*}

theorem contr_ex.{u} : ∃ c : ∀ {V : Type u} (G : SimpleGraph V) (X : Set V), SimpleGraph (Option X),
    ∀ {V : Type u} (G : SimpleGraph V) (X : Set V) (a b : Option X), (c G X).Adj a b ↔
      Option.elim a (Option.elim b False fun y => ∃ x, x ∉ X ∧ G.Adj y x)
        (fun x => Option.elim b (∃ y, y ∉ X ∧ G.Adj x y) (fun y => G.Adj x y)) :=
  ⟨fun G X => { Adj := fun a b => Option.elim a (Option.elim b False fun y => ∃ x, x ∉ X ∧ G.Adj y x) (fun x => Option.elim b (∃ y, y ∉ X ∧ G.Adj x y) (fun y => G.Adj x y))
                symm := ⟨fun a b h => by cases a <;> cases b <;> first | exact h | exact G.adj_symm h⟩
                loopless := ⟨fun a h => by cases a <;> first | exact h | exact G.loopless.irrefl _ h⟩ },
   fun _ _ _ _ => Iff.rfl⟩

theorem contr_adj {G : SimpleGraph V} {X : Set V} {a b : Option X} :
    (Classical.choose contr_ex G X).Adj a b ↔
      Option.elim a (Option.elim b False fun y => ∃ x, x ∉ X ∧ G.Adj y x)
        (fun x => Option.elim b (∃ y, y ∉ X ∧ G.Adj x y) (fun y => G.Adj x y)) :=
  Classical.choose_spec contr_ex G X a b


variable {G : SimpleGraph V} {X : Set V}

@[simp] lemma contr_adj_ss {x y : X} : ((Classical.choose contr_ex G X)).Adj (some x) (some y) ↔ G.Adj x y := contr_adj
@[simp] lemma contr_adj_sn {x : X} : ((Classical.choose contr_ex G X)).Adj (some x) none ↔ ∃ y, y ∉ X ∧ G.Adj x y :=
  contr_adj
@[simp] lemma contr_adj_ns {x : X} : ((Classical.choose contr_ex G X)).Adj none (some x) ↔ ∃ y, y ∉ X ∧ G.Adj x y :=
  contr_adj
@[simp] lemma contr_adj_nn : ¬ ((Classical.choose contr_ex G X)).Adj none none := fun h => contr_adj.mp h

open Classical in


lemma collapse_of_mem {v : V} (h : v ∈ X) : (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) = some ⟨v, h⟩ := by
  simp [h]
lemma collapse_of_not_mem {v : V} (h : v ∉ X) : (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) = none := by
  simp [h]

theorem contr_isEdgeConnected {k : ℕ} (hG : G.IsEdgeConnected k)
    (hXc : Xᶜ.Nonempty)
    (huniq : ∀ x ∈ X, ∀ y z, y ∉ X → z ∉ X → G.Adj x y → G.Adj x z → y = z) :
    ((Classical.choose contr_ex G X)).IsEdgeConnected k := by
  rw [isEdgeConnected_iff_cut] at hG ⊢
  intro Z' hZ' hZc'
  let Z : Set V := {v | (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) ∈ Z'}
  have hZ : Z.Nonempty := by
    obtain ⟨p, hp⟩ := hZ'
    cases p with
    | none => obtain ⟨y, hy⟩ := hXc; exact ⟨y, by simp [Z, collapse_of_not_mem hy, hp]⟩
    | some x => exact ⟨x, by simp [Z, collapse_of_mem x.2, hp]⟩
  have hZc : Zᶜ.Nonempty := by
    obtain ⟨p, hp⟩ := hZc'
    cases p with
    | none => obtain ⟨y, hy⟩ := hXc; exact ⟨y, by simpa [Z, collapse_of_not_mem hy] using hp⟩
    | some x => exact ⟨x, by simpa [Z, collapse_of_mem x.2] using hp⟩
  refine (hG Z hZ hZc).trans ?_

  have hmaps : Set.MapsTo (Sym2.map ((fun v => (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none))))) ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}) ({zZe | zZe ∈ (((Classical.choose contr_ex G X))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z' : Set _) ∧ zZy ∉ (Z' : Set _)}) := by
    rintro e ⟨he, u, w, rfl, hu, hw⟩
    have hadj : G.Adj u w := he
    refine ⟨?_, (@dite (Option X) (u ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨u, zZh⟩) (fun _ => none)), (@dite (Option X) (w ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨w, zZh⟩) (fun _ => none)), by simp, hu, hw⟩
    show ((Classical.choose contr_ex G X)).Adj ((@dite (Option X) (u ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨u, zZh⟩) (fun _ => none))) ((@dite (Option X) (w ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨w, zZh⟩) (fun _ => none)))
    by_cases hux : u ∈ X <;> by_cases hwx : w ∈ X
    · rw [collapse_of_mem hux, collapse_of_mem hwx]; exact contr_adj.mpr hadj
    · rw [collapse_of_mem hux, collapse_of_not_mem hwx]; exact contr_adj.mpr ⟨w, hwx, hadj⟩
    · rw [collapse_of_not_mem hux, collapse_of_mem hwx]; exact contr_adj.mpr ⟨u, hux, hadj.symm⟩
    · exfalso
      apply hw
      show (@dite (Option X) (w ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨w, zZh⟩) (fun _ => none)) ∈ Z'
      rw [collapse_of_not_mem hwx]
      have : (@dite (Option X) (u ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨u, zZh⟩) (fun _ => none)) ∈ Z' := hu
      rwa [collapse_of_not_mem hux] at this
  have hinj : Set.InjOn (Sym2.map ((fun v => (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none))))) ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}) := by
    rintro e ⟨he, u, w, rfl, hu, hw⟩ f ⟨hf, u', w', rfl, hu', hw'⟩ heq
    have hadj : G.Adj u w := he
    have hadj' : G.Adj u' w' := hf
    simp only [Sym2.map_mk] at heq

    have key : ∀ {a b : V}, (@dite (Option X) (a ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨a, zZh⟩) (fun _ => none)) ∈ Z' → (@dite (Option X) (b ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨b, zZh⟩) (fun _ => none)) ∉ Z' → a ∈ X ∨ b ∈ X := by
      intro a b ha hb
      by_contra h
      push Not at h
      rw [collapse_of_not_mem h.1] at ha; rw [collapse_of_not_mem h.2] at hb
      exact hb ha
    have hcol : ∀ {a b : V}, (@dite (Option X) (a ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨a, zZh⟩) (fun _ => none)) = (@dite (Option X) (b ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨b, zZh⟩) (fun _ => none)) → a ∈ X → a = b := by
      intro a b h ha
      by_cases hb : b ∈ X
      · rw [collapse_of_mem ha, collapse_of_mem hb] at h
        exact congrArg Subtype.val (Option.some.inj h)
      · rw [collapse_of_mem ha, collapse_of_not_mem hb] at h; exact absurd h (by simp)
    have hout : ∀ {a b c : V}, a ∈ X → b ∉ X → c ∉ X → G.Adj a b → G.Adj a c → b = c :=
      fun ha hb hc h1 h2 => huniq _ ha _ _ hb hc h1 h2
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases key hu hw with hux | hwx
      · have := hcol h1 hux; subst this
        by_cases hwx : w ∈ X
        · rw [hcol h2 hwx]
        · have hw'x : w' ∉ X := fun h => by
            rw [collapse_of_not_mem hwx, collapse_of_mem h] at h2; exact absurd h2 (by simp)
          rw [hout hux hwx hw'x hadj hadj']
      · have := hcol h2 hwx; subst this
        by_cases hux : u ∈ X
        · rw [hcol h1 hux]
        · have hu'x : u' ∉ X := fun h => by
            rw [collapse_of_not_mem hux, collapse_of_mem h] at h1; exact absurd h1 (by simp)
          rw [hout hwx hux hu'x hadj.symm hadj'.symm]
    · rcases key hu hw with hux | hwx
      · have := hcol h1 hux; subst this
        by_cases hwx : w ∈ X
        · rw [hcol h2 hwx, Sym2.eq_swap]
        · have hu'x : u' ∉ X := fun h => by
            rw [collapse_of_not_mem hwx, collapse_of_mem h] at h2; exact absurd h2 (by simp)
          rw [hout hux hwx hu'x hadj hadj'.symm, Sym2.eq_swap]
      · have := hcol h2 hwx; subst this
        by_cases hux : u ∈ X
        · rw [hcol h1 hux, Sym2.eq_swap]
        · have hw'x : w' ∉ X := fun h => by
            rw [collapse_of_not_mem hux, collapse_of_mem h] at h1; exact absurd h1 (by simp)
          rw [hout hwx hux hw'x hadj.symm hadj', Sym2.eq_swap]
  calc ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard = (Sym2.map ((fun v => (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)))) '' {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard := (hinj.encard_image).symm
    _ ≤ _ := Set.encard_le_encard hmaps.image_subset

end Contr
end Q36

namespace Q36
open SimpleGraph
section Cubic
variable {V : Type*} {G : SimpleGraph V} {X : Set V}



lemma contr_nbr_some (x : X) :
    ((Classical.choose contr_ex G X)).neighborSet (some x) =
      (some '' {y : X | G.Adj x y}) ∪ {p | p = none ∧ ∃ y, y ∉ X ∧ G.Adj x y} := by
  ext p
  cases p with
  | none => simp [mem_neighborSet]
  | some y => simp [mem_neighborSet]

lemma contr_nbr_none :
    ((Classical.choose contr_ex G X)).neighborSet none = some '' {x : X | ∃ y, y ∉ X ∧ G.Adj x y} := by
  ext p
  cases p with
  | none => simp [mem_neighborSet]
  | some y => simp [mem_neighborSet]

lemma ncard_subtype_adj [Finite V] (x : X) :
    {y : X | G.Adj x y}.ncard = (G.neighborSet x ∩ X).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext y; simp [mem_neighborSet, and_comm]

theorem contr_cubic [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3))
    (huniq : ∀ x ∈ X, ∀ y z, y ∉ X → z ∉ X → G.Adj x y → G.Adj x z → y = z)
    (hb : ({zZx | zZx ∈ (X : Set _) ∧ ∃ zZy, zZy ∉ (X : Set _) ∧ G.Adj zZx zZy}).ncard = 3) : (∀ zZv, ((((Classical.choose contr_ex G X))).neighborSet zZv).ncard = 3) := by
  intro p
  cases p with
  | none =>
    rw [contr_nbr_none, Set.ncard_image_of_injective _ (Option.some_injective _), ← hb,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1; ext y; simp [and_comm]
  | some x =>
    rw [contr_nbr_some, Set.ncard_union_eq, Set.ncard_image_of_injective _ (Option.some_injective _),
      ncard_subtype_adj]
    · have h3 := hG x
      have hsplit : G.neighborSet x = (G.neighborSet x ∩ X) ∪ (G.neighborSet x \ X) := by
        ext y; by_cases hy : y ∈ X <;> simp [hy]
      rw [hsplit, Set.ncard_union_eq (by
        rw [Set.disjoint_left]; intro y h1 h2; exact h2.2 h1.2)] at h3
      by_cases hout : ∃ y, y ∉ X ∧ G.Adj x y
      · obtain ⟨y, hy, hxy⟩ := hout
        have : G.neighborSet x \ X = {y} := by
          ext z; simp only [Set.mem_diff, mem_neighborSet, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1, h2⟩; exact huniq x x.2 z y h2 hy h1 hxy
          · rintro rfl; exact ⟨hxy, hy⟩
        rw [this, Set.ncard_singleton] at h3
        have : {p : Option X | p = none ∧ ∃ y, y ∉ X ∧ G.Adj x y} = {none} := by
          ext p; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
          exact ⟨fun h => h.1, fun h => ⟨h, y, hy, hxy⟩⟩
        rw [this, Set.ncard_singleton]; omega
      · push Not at hout
        have : G.neighborSet x \ X = ∅ := by
          ext z; simp only [Set.mem_diff, mem_neighborSet, Set.mem_empty_iff_false, iff_false,
            not_and, not_not]
          intro h; by_contra hz; exact hout z hz h
        rw [this, Set.ncard_empty] at h3
        have : {p : Option X | p = none ∧ ∃ y, y ∉ X ∧ G.Adj x y} = ∅ := by
          ext p; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
          rintro - ⟨y, hy, h⟩; exact hout y hy h
        rw [this, Set.ncard_empty]; omega
    · rw [Set.disjoint_left]; rintro p ⟨y, -, rfl⟩ ⟨h, -⟩; exact absurd h (by simp)

end Cubic
end Q36

namespace Q36
open SimpleGraph
section Lift
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma collapse_val (x : X) : (@dite (Option X) (((x : V)) ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨((x : V)), zZh⟩) (fun _ => none)) = some x := collapse_of_mem x.2

lemma lift_walk {p q : Option X} (w : ((Classical.choose contr_ex G X)).Walk p q) : ∀ (x y : X), p = some x →
    q = some y → none ∉ w.support →
    ∃ r : G.Walk x y, r.support.map ((fun v => (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)))) = w.support ∧ (∀ v ∈ r.support, v ∈ X) ∧
      r.edges.map (Sym2.map ((fun v => (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none))))) = w.edges := by
  induction w with
  | nil =>
    intro x y hp hq _
    subst hp; cases (Option.some_injective _ hq)
    exact ⟨.nil, by simp [collapse_val], by simp, by simp⟩
  | @cons a r b h w ih =>
    intro x y hp hq hn
    subst hp
    cases r with
    | none => simp at hn
    | some z =>
      obtain ⟨r', h1, h2, h3⟩ := ih z y rfl hq (fun h => hn (by simp [h]))
      have hadj : G.Adj x z := contr_adj.mp h
      refine ⟨.cons hadj r', ?_, ?_, ?_⟩
      · simp [h1, collapse_val]
      · intro v hv
        simp only [Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact x.2
        · exact h2 v hv
      · simp [h3, collapse_val]

end Lift
end Q36

namespace Q36
open SimpleGraph
section Fan
variable {V : Type*} {G : SimpleGraph V}

lemma path_split_last {s v : V} (hsv : s ≠ v) (p : G.Walk s v) (hp : p.IsPath) :
    ∃ (w : V) (h : G.Adj w v) (q : G.Walk s w), q.IsPath ∧ v ∉ q.support ∧
      p = q.concat h := by
  have hr : p.reverse.IsPath := hp.reverse
  cases hq : p.reverse with
  | nil => exact absurd rfl hsv
  | @cons _ w _ h r =>
    rw [hq] at hr
    have hrp : r.IsPath := hr.of_cons
    have hvr : v ∉ r.support := by
      have := hr.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at this
      exact this.1
    refine ⟨w, h.symm, r.reverse, hrp.reverse, by simpa using hvr, ?_⟩
    have : p = (p.reverse).reverse := by simp
    rw [this, hq, Walk.reverse_cons]
    simp [Walk.concat]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem fan3 (hG : G.IsEdgeConnected 3) {s v : V} (hsv : s ≠ v) :
    ∃ (w : Fin 3 → V) (P : ∀ i, G.Walk s (w i)), Function.Injective w ∧
      (∀ i, G.Adj (w i) v) ∧ (∀ i, v ∉ (P i).support) ∧ (∀ i, (P i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ e ∈ (P i).edges, e ∉ (P j).edges := by
  obtain ⟨Q, hQ, hd⟩ := edge_menger_st hsv (hG s v)
  choose w h q hq hv heq using fun i => path_split_last hsv (Q i) (hQ i)
  refine ⟨w, q, ?_, h, hv, hq, ?_⟩
  · intro i j hij
    by_contra hne
    have hi : s(w i, v) ∈ (Q i).edges := by rw [heq i]; simp [Walk.edges_concat]
    have hj : s(w j, v) ∈ (Q j).edges := by rw [heq j]; simp [Walk.edges_concat]
    rw [hij] at hi
    exact hd i j hne _ hi hj
  · intro i j hij e hi hj
    have hi' : e ∈ (Q i).edges := by rw [heq i]; simp [Walk.edges_concat, hi]
    have hj' : e ∈ (Q j).edges := by rw [heq j]; simp [Walk.edges_concat, hj]
    exact hd i j hij e hi' hj'

end Fan
end Q36

namespace Q36
open SimpleGraph
section Conn
variable {V : Type*} {G : SimpleGraph V}

lemma cut_le_of_closed (Z : Set V) (p q : V)
    (hZ : ∀ z ∈ Z, ∀ y, G.Adj z y → y ∈ Z ∨ y = p ∨ y = q) :
    ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard ≤ (G.neighborSet p ∩ Z).encard + (G.neighborSet q ∩ Z).encard := by
  have hsub : {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ⊆ (fun z => s(z, p)) '' (G.neighborSet p ∩ Z) ∪
      (fun z => s(z, q)) '' (G.neighborSet q ∩ Z) := by
    rintro e ⟨he, z, y, rfl, hz, hy⟩
    have hadj : G.Adj z y := he
    rcases hZ z hz y hadj with h | rfl | rfl
    · exact absurd h hy
    · exact Or.inl ⟨z, ⟨hadj.symm, hz⟩, rfl⟩
    · exact Or.inr ⟨z, ⟨hadj.symm, hz⟩, rfl⟩
  calc ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ _ := add_le_add (Set.encard_image_le _ _) (Set.encard_image_le _ _)

lemma nbr_split_le (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) [Finite V] (p : V) {Z W : Set V} (hd : Disjoint Z W) :
    (G.neighborSet p ∩ Z).encard + (G.neighborSet p ∩ W).encard ≤ 3 := by
  rw [← Set.encard_union_eq (Set.disjoint_of_subset Set.inter_subset_right
    Set.inter_subset_right hd)]
  calc _ ≤ (G.neighborSet p).encard := Set.encard_le_encard (by
        rintro x (h | h) <;> exact h.1)
    _ = 3 := by rw [Set.Finite.cast_ncard_eq (Set.toFinite _) |>.symm, hG p]; rfl

theorem reach_avoid_one [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) (hc : G.IsEdgeConnected 3) {p x y : V}
    (hx : x ≠ p) (hy : y ≠ p) :
    ∃ r : G.Walk x y, p ∉ r.support := by
  by_contra hno
  push Not at hno
  let H := G.induce {v | v ≠ p}
  let Z : Set V := {v | ∃ hv : v ≠ p, H.Reachable ⟨x, hx⟩ ⟨v, hv⟩}
  have hxZ : x ∈ Z := ⟨hx, Reachable.refl _⟩
  have hyZ : y ∉ Z := by
    rintro ⟨_, ⟨r⟩⟩
    have h0 : p ∈ (r.map (Embedding.induce {v | v ≠ p}).toHom).support := hno _
    rw [Walk.support_map, List.mem_map] at h0
    obtain ⟨v, _, h⟩ := h0
    exact v.2 h
  have hpZ : p ∉ Z := fun ⟨h, _⟩ => h rfl
  have closed : ∀ z ∈ Z, ∀ w, G.Adj z w → w ∈ Z ∨ w = p ∨ w = p := by
    rintro z ⟨hz, hr⟩ w hzw
    by_cases hw : w = p
    · exact Or.inr (Or.inl hw)
    · exact Or.inl ⟨hw, hr.trans (Adj.reachable (by simpa [H] using hzw))⟩
  let W : Set V := (Z ∪ {p})ᶜ
  have hyW : y ∈ W := by simp [W, hyZ, hy]
  have closedW : ∀ z ∈ W, ∀ w, G.Adj z w → w ∈ W ∨ w = p ∨ w = p := by
    intro z hz w hzw
    by_cases hw : w = p
    · exact Or.inr (Or.inl hw)
    · left
      intro hwZ
      rcases hwZ with hwZ | hwZ
      · rcases closed w hwZ z hzw.symm with h | h | h
        · exact hz (Or.inl h)
        · exact hz (Or.inr h)
        · exact hz (Or.inr h)
      · exact hw hwZ
  rw [isEdgeConnected_iff_cut] at hc
  have h1 := (hc Z ⟨x, hxZ⟩ ⟨y, hyZ⟩).trans (cut_le_of_closed Z p p closed)
  have h2 := (hc W ⟨y, hyW⟩ ⟨x, by simp [W, hxZ]⟩).trans (cut_le_of_closed W p p closedW)
  have h3 := nbr_split_le hG p (Z := Z) (W := W) (by
    rw [Set.disjoint_left]; intro v hv hw; exact hw (Or.inl hv))
  have hA := (G.neighborSet p ∩ Z).encard
  have hfin1 : (G.neighborSet p ∩ Z).encard ≠ ⊤ := Set.encard_ne_top_iff.mpr (Set.toFinite _)
  have hfin2 : (G.neighborSet p ∩ W).encard ≠ ⊤ := Set.encard_ne_top_iff.mpr (Set.toFinite _)
  generalize (G.neighborSet p ∩ Z).encard = A at h1 h3 hfin1
  generalize (G.neighborSet p ∩ W).encard = B at h2 h3 hfin2
  lift A to ℕ using hfin1
  lift B to ℕ using hfin2
  norm_cast at h1 h2 h3
  omega

end Conn
end Q36

namespace Q36
open SimpleGraph
section Conn2
variable {V : Type*} {G : SimpleGraph V}

lemma nbr_split3_le (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) [Finite V] (p : V) {Z W Q : Set V} (h1 : Disjoint Z W)
    (h2 : Disjoint Z Q) (h3 : Disjoint W Q) :
    (G.neighborSet p ∩ Z).encard + (G.neighborSet p ∩ W).encard +
      (G.neighborSet p ∩ Q).encard ≤ 3 := by
  rw [← Set.encard_union_eq (Set.disjoint_of_subset Set.inter_subset_right
    Set.inter_subset_right h1), ← Set.encard_union_eq (by
      rw [Set.disjoint_left]; rintro x (hx | hx) hq
      · exact Set.disjoint_left.mp h2 hx.2 hq.2
      · exact Set.disjoint_left.mp h3 hx.2 hq.2)]
  calc _ ≤ (G.neighborSet p).encard := Set.encard_le_encard (by
        rintro x ((h | h) | h) <;> exact h.1)
    _ = 3 := by rw [Set.Finite.cast_ncard_eq (Set.toFinite _) |>.symm, hG p]; rfl

lemma cut_le_two (Z : Set V) (p q : V) (W : Set V)
    (hZ : ∀ z ∈ Z, ∀ y, G.Adj z y → y ∈ Z ∨ y = p ∨ y = q)
    (hp : ∀ y, G.Adj p y → y ∈ Z ∨ y ∈ W ∨ y = q) (hpZ : p ∉ Z) (hqZ : q ≠ p) :
    ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (((Z ∪ {p})) : Set _) ∧ zZy ∉ (((Z ∪ {p})) : Set _)}).encard ≤ (G.neighborSet q ∩ Z).encard +
      ((G.neighborSet p ∩ W).encard + (G.neighborSet p ∩ {q}).encard) := by
  have hsub : {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (((Z ∪ {p})) : Set _) ∧ zZy ∉ (((Z ∪ {p})) : Set _)} ⊆ (fun z => s(z, q)) '' (G.neighborSet q ∩ Z) ∪
      ((fun w => s(p, w)) '' (G.neighborSet p ∩ W) ∪
        (fun w => s(p, w)) '' (G.neighborSet p ∩ {q})) := by
    rintro e ⟨he, z, y, rfl, hz, hy⟩
    have hadj : G.Adj z y := he
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hz hy
    rcases hz with hz | rfl
    · rcases hZ z hz y hadj with h | h | rfl
      · exact absurd h hy.1
      · exact absurd h hy.2
      · exact Or.inl ⟨z, ⟨hadj.symm, hz⟩, rfl⟩
    · rcases hp y hadj with h | h | rfl
      · exact absurd h hy.1
      · exact Or.inr (Or.inl ⟨y, ⟨hadj, h⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨y, ⟨hadj, rfl⟩, rfl⟩)
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ _ := add_le_add (Set.encard_image_le _ _)
        ((Set.encard_union_le _ _).trans (add_le_add (Set.encard_image_le _ _)
          (Set.encard_image_le _ _)))

theorem reach_avoid_two [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) (hc : G.IsEdgeConnected 3) {p q x y : V}
    (hpq : p ≠ q) (hxp : x ≠ p) (hxq : x ≠ q) (hyp : y ≠ p) (hyq : y ≠ q) :
    ∃ r : G.Walk x y, p ∉ r.support ∧ q ∉ r.support := by
  by_contra hno
  push Not at hno
  let H := G.induce {v | v ≠ p ∧ v ≠ q}
  let Z : Set V := {v | ∃ hv : v ≠ p ∧ v ≠ q, H.Reachable ⟨x, hxp, hxq⟩ ⟨v, hv⟩}
  have hxZ : x ∈ Z := ⟨⟨hxp, hxq⟩, Reachable.refl _⟩
  have hyZ : y ∉ Z := by
    rintro ⟨_, ⟨r⟩⟩
    have h0 := hno (r.map (Embedding.induce {v | v ≠ p ∧ v ≠ q}).toHom)
    by_cases hp0 : p ∈ (r.map (Embedding.induce {v | v ≠ p ∧ v ≠ q}).toHom).support
    · rw [Walk.support_map, List.mem_map] at hp0
      obtain ⟨v, _, h⟩ := hp0; exact v.2.1 h
    · have hq0 : q ∈ (r.map (Embedding.induce {v | v ≠ p ∧ v ≠ q}).toHom).support := h0 hp0
      rw [Walk.support_map, List.mem_map] at hq0
      obtain ⟨v, _, h⟩ := hq0; exact v.2.2 h
  have hpZ : p ∉ Z := fun ⟨h, _⟩ => h.1 rfl
  have hqZ : q ∉ Z := fun ⟨h, _⟩ => h.2 rfl
  have closed : ∀ z ∈ Z, ∀ w, G.Adj z w → w ∈ Z ∨ w = p ∨ w = q := by
    rintro z ⟨hz, hr⟩ w hzw
    by_cases hw : w = p
    · exact Or.inr (Or.inl hw)
    by_cases hw' : w = q
    · exact Or.inr (Or.inr hw')
    exact Or.inl ⟨⟨hw, hw'⟩, hr.trans (Adj.reachable (by simpa [H] using hzw))⟩
  let W : Set V := (Z ∪ {p, q})ᶜ
  have hyW : y ∈ W := by simp [W, hyZ, hyp, hyq]
  have hxW : x ∉ W := by simp [W, hxZ]
  have closedW : ∀ z ∈ W, ∀ w, G.Adj z w → w ∈ W ∨ w = p ∨ w = q := by
    intro z hz w hzw
    by_cases hw : w = p
    · exact Or.inr (Or.inl hw)
    by_cases hw' : w = q
    · exact Or.inr (Or.inr hw')
    left
    rintro (hwZ | hwpq)
    · rcases closed w hwZ z hzw.symm with h | h | h
      · exact hz (Or.inl h)
      · exact hz (Or.inr (Or.inl h))
      · exact hz (Or.inr (Or.inr h))
    · rcases hwpq with h | h
      · exact hw h
      · exact hw' h
  have hpW : p ∉ W := by simp [W]
  have hqW : q ∉ W := by simp [W]
  have adjp : ∀ w, G.Adj p w → w ∈ Z ∨ w ∈ W ∨ w = q := by
    intro w _
    by_cases h1 : w ∈ Z
    · exact Or.inl h1
    by_cases h2 : w = q
    · exact Or.inr (Or.inr h2)
    by_cases h3 : w = p
    · subst h3; exact absurd ‹G.Adj w w› (G.loopless.irrefl _)
    exact Or.inr (Or.inl (by simp [W, h1, h2, h3]))
  have adjq : ∀ w, G.Adj q w → w ∈ Z ∨ w ∈ W ∨ w = p := by
    intro w _
    by_cases h1 : w ∈ Z
    · exact Or.inl h1
    by_cases h2 : w = p
    · exact Or.inr (Or.inr h2)
    by_cases h3 : w = q
    · subst h3; exact absurd ‹G.Adj w w› (G.loopless.irrefl _)
    exact Or.inr (Or.inl (by simp [W, h1, h2, h3]))
  rw [isEdgeConnected_iff_cut] at hc
  have dZ := (hc Z ⟨x, hxZ⟩ ⟨y, hyZ⟩).trans (cut_le_of_closed Z p q closed)
  have dW := (hc W ⟨y, hyW⟩ ⟨x, hxW⟩).trans (cut_le_of_closed W p q closedW)
  have dZp := (hc (Z ∪ {p}) ⟨x, Or.inl hxZ⟩ ⟨y, by simp [hyZ, hyp]⟩).trans
    (cut_le_two Z p q W closed adjp hpZ hpq.symm)
  have dZq := (hc (Z ∪ {q}) ⟨x, Or.inl hxZ⟩ ⟨y, by simp [hyZ, hyq]⟩).trans
    (cut_le_two Z q p W (fun z hz w h => (closed z hz w h).imp_right Or.symm) (fun w h => by
      rcases adjq w h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)) hqZ hpq)
  have dZW : Disjoint Z W := by rw [Set.disjoint_left]; intro v hv hw; exact hw (Or.inl hv)
  have sp := nbr_split3_le hG p (Z := Z) (W := W) (Q := {q}) dZW
    (by simpa using hqZ) (by simpa using hqW)
  have sq := nbr_split3_le hG q (Z := Z) (W := W) (Q := {p}) dZW
    (by simpa using hpZ) (by simpa using hpW)
  have hpq' : (G.neighborSet p ∩ {q}).encard = (G.neighborSet q ∩ {p}).encard := by
    by_cases h : G.Adj p q
    · rw [Set.inter_eq_right.mpr (by simpa using h), Set.inter_eq_right.mpr (by simpa using h.symm)]
      simp
    · rw [Set.inter_singleton_eq_empty.mpr (by simpa using h),
        Set.inter_singleton_eq_empty.mpr (by simpa using fun h' => h h'.symm)]
  have fin : ∀ S : Set V, S.encard ≠ ⊤ := fun S => Set.encard_ne_top_iff.mpr (Set.toFinite _)
  rw [hpq'] at dZp sp
  generalize (G.neighborSet p ∩ Z).encard = a1 at *
  generalize (G.neighborSet q ∩ Z).encard = a2 at *
  generalize (G.neighborSet p ∩ W).encard = b1 at *
  generalize (G.neighborSet q ∩ W).encard = b2 at *
  generalize (G.neighborSet q ∩ {p}).encard = g at *
  have f1 : a1 ≠ ⊤ := by intro h; rw [h] at sp; simp at sp
  have f2 : a2 ≠ ⊤ := by intro h; rw [h] at sq; simp at sq
  have f3 : b1 ≠ ⊤ := by intro h; rw [h] at sp; simp at sp
  have f4 : b2 ≠ ⊤ := by intro h; rw [h] at sq; simp at sq
  have f5 : g ≠ ⊤ := by intro h; rw [h] at sq; simp at sq
  lift a1 to ℕ using f1
  lift a2 to ℕ using f2
  lift b1 to ℕ using f3
  lift b2 to ℕ using f4
  lift g to ℕ using f5
  norm_cast at *
  omega

end Conn2
end Q36

namespace Q36
open SimpleGraph
section Supp
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (p q : V)

theorem supp_ex.{u} : ∃ c : ∀ {V : Type u} (G : SimpleGraph V) (p q : V), SimpleGraph {v : V // v ≠ p ∧ v ≠ q},
    ∀ {V : Type u} (G : SimpleGraph V) (p q : V) (u w : {v : V // v ≠ p ∧ v ≠ q}), (c G p q).Adj u w ↔
      G.Adj u w ∨ ((u : V) ≠ w ∧ ((G.Adj u p ∧ G.Adj w p) ∨ (G.Adj u q ∧ G.Adj w q))) :=
  ⟨fun G p q => { Adj := fun u w => G.Adj u w ∨ (u.1 ≠ w.1 ∧ ((G.Adj u p ∧ G.Adj w p) ∨ (G.Adj u q ∧ G.Adj w q)))
                  symm := ⟨fun u w h => by rcases h with h | ⟨hne, h | h⟩ <;> first | exact Or.inl (G.adj_symm h) | exact Or.inr ⟨hne.symm, Or.inl ⟨h.2, h.1⟩⟩ | exact Or.inr ⟨hne.symm, Or.inr ⟨h.2, h.1⟩⟩⟩
                  loopless := ⟨fun u h => by rcases h with h | ⟨hne, _⟩ <;> first | exact G.loopless.irrefl _ h | exact hne rfl⟩ },
   fun _ _ _ _ _ => Iff.rfl⟩

theorem supp_adj {G : SimpleGraph V} {p q : V} {u w : {v : V // v ≠ p ∧ v ≠ q}} :
    (Classical.choose supp_ex G p q).Adj u w ↔
      G.Adj u w ∨ ((u : V) ≠ w ∧ ((G.Adj u p ∧ G.Adj w p) ∨ (G.Adj u q ∧ G.Adj w q))) :=
  Classical.choose_spec supp_ex G p q u w



variable {G p q}

lemma supp_lift_aux (hpq : p ≠ q) {u v : {x : V // x ≠ p ∧ x ≠ q}} (w : ((Classical.choose supp_ex G p q)).Walk u v) :
    ∃ r : G.Walk u v, (w.support.map Subtype.val).Sublist r.support ∧
      (∀ x ∈ r.support, x ∈ w.support.map Subtype.val ∨ x = p ∨ x = q) ∧
      r.edges = (w.darts.map fun d => (if G.Adj d.fst d.snd then [s((d.fst : V), (d.snd : V))] else if G.Adj d.fst p ∧ G.Adj d.snd p then [s((d.fst : V), p), s(p, (d.snd : V))] else [s((d.fst : V), q), s(q, (d.snd : V))])).flatten := by
  induction w with
  | nil => exact ⟨.nil, by simp, by simp, by simp⟩
  | @cons a b c h w ih =>
    obtain ⟨r, h1, h2, h3⟩ := ih
    by_cases hab : G.Adj a b
    · refine ⟨.cons hab r, ?_, ?_, ?_⟩
      · simpa using h1
      · intro x hx
        simp only [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · left; simp
        · rcases h2 x hx with h | h
          · left; simp only [Walk.support_cons, List.map_cons, List.mem_cons]; exact Or.inr h
          · exact Or.inr h
      · simp [h3, hab]
    · by_cases hp : G.Adj a p ∧ G.Adj b p
      · refine ⟨.cons hp.1 (.cons hp.2.symm r), ?_, ?_, ?_⟩
        · simp only [Walk.support_cons, List.map_cons]
          exact List.Sublist.cons₂ _ (List.Sublist.cons _ h1)
        · intro x hx
          simp only [Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · left; simp
          · right; left; rfl
          · rcases h2 x hx with h | h
            · left; simp only [Walk.support_cons, List.map_cons, List.mem_cons]; exact Or.inr h
            · exact Or.inr h
        · simp [h3, hab, hp]
      · have hq : G.Adj a q ∧ G.Adj b q := by
          rcases supp_adj.mp h with h | ⟨_, h | h⟩
          · exact absurd h hab
          · exact absurd h hp
          · exact h
        refine ⟨.cons hq.1 (.cons hq.2.symm r), ?_, ?_, ?_⟩
        · simp only [Walk.support_cons, List.map_cons]
          exact List.Sublist.cons₂ _ (List.Sublist.cons _ h1)
        · intro x hx
          simp only [Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · left; simp
          · right; right; rfl
          · rcases h2 x hx with h | h
            · left; simp only [Walk.support_cons, List.map_cons, List.mem_cons]; exact Or.inr h
            · exact Or.inr h
        · simp [h3, hab, hp]

end Supp
end Q36

namespace Q36
open SimpleGraph
section Supp2
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {p q : V}


lemma imgL_cases {x y : {v : V // v ≠ p ∧ v ≠ q}} (hxy : ((Classical.choose supp_ex G p q)).Adj x y) {e : Sym2 V}
    (he : e ∈ (if G.Adj x y then [s((x : V), (y : V))] else if G.Adj x p ∧ G.Adj y p then [s((x : V), p), s(p, (y : V))] else [s((x : V), q), s(q, (y : V))])) :
    (G.Adj x y ∧ e = s((x : V), y)) ∨
    (G.Adj x p ∧ G.Adj y p ∧ (e = s((x : V), p) ∨ e = s((y : V), p))) ∨
    (G.Adj x q ∧ G.Adj y q ∧ (e = s((x : V), q) ∨ e = s((y : V), q))) := by
  skip
  split_ifs at he with h1 h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; exact Or.inl ⟨h1, he⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    refine Or.inr (Or.inl ⟨h2.1, h2.2, ?_⟩)
    rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr Sym2.eq_swap
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    have hq : G.Adj x q ∧ G.Adj y q := by
      rcases supp_adj.mp hxy with h | ⟨_, h | h⟩
      · exact absurd h h1
      · exact absurd h h2
      · exact h
    refine Or.inr (Or.inr ⟨hq.1, hq.2, ?_⟩)
    rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr Sym2.eq_swap

lemma hub_eq {p q : V} (hp : (∀ zZx zZy zZy2, zZx ≠ zZy → zZx ≠ zZy2 → G.Adj p zZx → G.Adj p zZy → G.Adj p zZy2 → zZx ≠ q → zZy ≠ q → zZy2 ≠ q → zZy = zZy2)) {x y x' y' : V} (hxp : x ≠ p) (hyp : y ≠ p)
    (hx'p : x' ≠ p) (hy'p : y' ≠ p) (hxq : x ≠ q) (hyq : y ≠ q) (hx'q : x' ≠ q) (hy'q : y' ≠ q)
    (hne : x ≠ y) (hne' : x' ≠ y')
    (a1 : G.Adj x p) (a2 : G.Adj y p) (a3 : G.Adj x' p) (a4 : G.Adj y' p) {e : Sym2 V}
    (he : e = s(x, p) ∨ e = s(y, p)) (he' : e = s(x', p) ∨ e = s(y', p)) :
    s(x, y) = s(x', y') := by
  have key : ∀ {z z' : V}, z ≠ p → s(z, p) = s(z', p) → z = z' := by
    intro z z' hz h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exact absurd h1 hz
  have two := fun a b b' (h1 : a ≠ b) (h2 : a ≠ b') (h3 : G.Adj a p) (h4 : G.Adj b p)
    (h5 : G.Adj b' p) (h6 : a ≠ q) (h7 : b ≠ q) (h8 : b' ≠ q) =>
    hp a b b' h1 h2 h3.symm h4.symm h5.symm h6 h7 h8
  rcases he with rfl | rfl <;> rcases he' with h | h
  · have := key hxp h; subst this
    rw [two x y y' hne hne' a1 a2 a4 hxq hyq hy'q]
  · have := key hxp h; subst this
    rw [two x y x' hne hne'.symm a1 a2 a3 hxq hyq hx'q, Sym2.eq_swap]
  · have := key hyp h; subst this
    rw [two y x y' hne.symm hne' a2 a1 a4 hyq hxq hy'q, Sym2.eq_swap]
  · have := key hyp h; subst this
    rw [two y x x' hne.symm hne'.symm a2 a1 a3 hyq hxq hx'q]

lemma imgL_mem_eq (hpq : p ≠ q) (hp : (∀ zZx zZy zZy2, zZx ≠ zZy → zZx ≠ zZy2 → G.Adj p zZx → G.Adj p zZy → G.Adj p zZy2 → zZx ≠ q → zZy ≠ q → zZy2 ≠ q → zZy = zZy2)) (hq : (∀ zZx zZy zZy2, zZx ≠ zZy → zZx ≠ zZy2 → G.Adj q zZx → G.Adj q zZy → G.Adj q zZy2 → zZx ≠ p → zZy ≠ p → zZy2 ≠ p → zZy = zZy2))
    {x y x' y' : {v : V // v ≠ p ∧ v ≠ q}} (hxy : ((Classical.choose supp_ex G p q)).Adj x y)
    (hxy' : ((Classical.choose supp_ex G p q)).Adj x' y') {e : Sym2 V} (he : e ∈ (if G.Adj x y then [s((x : V), (y : V))] else if G.Adj x p ∧ G.Adj y p then [s((x : V), p), s(p, (y : V))] else [s((x : V), q), s(q, (y : V))]))
    (he' : e ∈ (if G.Adj x' y' then [s((x' : V), (y' : V))] else if G.Adj x' p ∧ G.Adj y' p then [s((x' : V), p), s(p, (y' : V))] else [s((x' : V), q), s(q, (y' : V))])) : s((x : V), y) = s((x' : V), y') := by
  have hne : (x : V) ≠ y := fun h => ((Classical.choose supp_ex G p q)).loopless.irrefl x (by
    rw [show x = y from Subtype.ext h] at hxy ⊢; exact hxy)
  have hne' : (x' : V) ≠ y' := fun h => ((Classical.choose supp_ex G p q)).loopless.irrefl x' (by
    rw [show x' = y' from Subtype.ext h] at hxy' ⊢; exact hxy')
  have nP : ∀ {z : {v : V // v ≠ p ∧ v ≠ q}} {w : V}, s((z : V), w) ≠ s(p, q) ∧
      ∀ u, s((z : V), w) = s(u, p) → w = p ∨ (z : V) = u := by
    intro z w
    refine ⟨fun h => ?_, fun u h => ?_⟩
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact z.2.1 h1
      · exact z.2.2 h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Or.inr h1
      · exact absurd h1 z.2.1
  have memE : ∀ {a b c : V}, s(a, b) = s(c, p) → a = p ∨ b = p := by
    intro a b c h
    have : p ∈ s(a, b) := by rw [h]; exact Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.mp this with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have memEq : ∀ {a b c : V}, s(a, b) = s(c, q) → a = q ∨ b = q := by
    intro a b c h
    have : q ∈ s(a, b) := by rw [h]; exact Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.mp this with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  rcases imgL_cases hxy he with ⟨_, rfl⟩ | ⟨a1, a2, h⟩ | ⟨a1, a2, h⟩ <;>
    rcases imgL_cases hxy' he' with ⟨_, h'⟩ | ⟨a3, a4, h'⟩ | ⟨a3, a4, h'⟩
  · exact h'
  · rcases h' with h' | h' <;> rcases memE h' with h'' | h'' <;>
      first | exact absurd h'' x.2.1 | exact absurd h'' y.2.1
  · rcases h' with h' | h' <;> rcases memEq h' with h'' | h'' <;>
      first | exact absurd h'' x.2.2 | exact absurd h'' y.2.2
  · rcases h with rfl | rfl <;> rcases memE h'.symm with h'' | h'' <;>
      first | exact absurd h'' x'.2.1 | exact absurd h'' y'.2.1
  · exact hub_eq hp x.2.1 y.2.1 x'.2.1 y'.2.1 x.2.2 y.2.2 x'.2.2 y'.2.2 hne hne' a1 a2 a3 a4 h h'
  · exfalso
    rcases h with rfl | rfl <;> rcases h' with h' | h' <;> rcases memEq h' with h'' | h'' <;>
      first | exact x.2.2 h'' | exact y.2.2 h'' | exact hpq h''
  · rcases h with rfl | rfl <;> rcases memEq h'.symm with h'' | h'' <;>
      first | exact absurd h'' x'.2.2 | exact absurd h'' y'.2.2
  · exfalso
    rcases h with rfl | rfl <;> rcases h' with h' | h' <;> rcases memE h' with h'' | h'' <;>
      first | exact x.2.1 h'' | exact y.2.1 h'' | exact hpq h''.symm
  · exact hub_eq hq x.2.2 y.2.2 x'.2.2 y'.2.2 x.2.1 y.2.1 x'.2.1 y'.2.1 hne hne' a1 a2 a3 a4 h h'

end Supp2
end Q36

namespace Q36
open SimpleGraph
section Supp3
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {p q : V}

lemma imgL_nodup {x y : {v : V // v ≠ p ∧ v ≠ q}} (hxy : ((Classical.choose supp_ex G p q)).Adj x y) :
    ((if G.Adj x y then [s((x : V), (y : V))] else if G.Adj x p ∧ G.Adj y p then [s((x : V), p), s(p, (y : V))] else [s((x : V), q), s(q, (y : V))])).Nodup := by
  have hne : (x : V) ≠ y := fun h => ((Classical.choose supp_ex G p q)).loopless.irrefl x (by
    rw [show x = y from Subtype.ext h] at hxy ⊢; exact hxy)
  skip
  split_ifs <;> simp [Sym2.eq_iff, hne, hne.symm, x.2.1, x.2.2]

lemma mem_flatten_darts {u v : {v : V // v ≠ p ∧ v ≠ q}} (w : ((Classical.choose supp_ex G p q)).Walk u v) {e : Sym2 V}
    (he : e ∈ (w.darts.map fun d => (if G.Adj d.fst d.snd then [s((d.fst : V), (d.snd : V))] else if G.Adj d.fst p ∧ G.Adj d.snd p then [s((d.fst : V), p), s(p, (d.snd : V))] else [s((d.fst : V), q), s(q, (d.snd : V))])).flatten) :
    ∃ d ∈ w.darts, e ∈ (if G.Adj d.fst d.snd then [s((d.fst : V), (d.snd : V))] else if G.Adj d.fst p ∧ G.Adj d.snd p then [s((d.fst : V), p), s(p, (d.snd : V))] else [s((d.fst : V), q), s(q, (d.snd : V))]) := by
  simpa [List.mem_flatten] using he

lemma supp_lift_disjoint (hpq : p ≠ q) (hp : (∀ zZx zZy zZy2, zZx ≠ zZy → zZx ≠ zZy2 → G.Adj p zZx → G.Adj p zZy → G.Adj p zZy2 → zZx ≠ q → zZy ≠ q → zZy2 ≠ q → zZy = zZy2)) (hq : (∀ zZx zZy zZy2, zZx ≠ zZy → zZx ≠ zZy2 → G.Adj q zZx → G.Adj q zZy → G.Adj q zZy2 → zZx ≠ p → zZy ≠ p → zZy2 ≠ p → zZy = zZy2))
    {u v u' v' : {v : V // v ≠ p ∧ v ≠ q}} (w : ((Classical.choose supp_ex G p q)).Walk u v)
    (w' : ((Classical.choose supp_ex G p q)).Walk u' v') (hd : ∀ e ∈ w.edges, e ∉ w'.edges) {e : Sym2 V}
    (he : e ∈ (w.darts.map fun d => (if G.Adj d.fst d.snd then [s((d.fst : V), (d.snd : V))] else if G.Adj d.fst p ∧ G.Adj d.snd p then [s((d.fst : V), p), s(p, (d.snd : V))] else [s((d.fst : V), q), s(q, (d.snd : V))])).flatten)
    (he' : e ∈ (w'.darts.map fun d => (if G.Adj d.fst d.snd then [s((d.fst : V), (d.snd : V))] else if G.Adj d.fst p ∧ G.Adj d.snd p then [s((d.fst : V), p), s(p, (d.snd : V))] else [s((d.fst : V), q), s(q, (d.snd : V))])).flatten) : False := by
  obtain ⟨d, hd1, h1⟩ := mem_flatten_darts w he
  obtain ⟨d', hd1', h1'⟩ := mem_flatten_darts w' he'
  have key := imgL_mem_eq hpq hp hq d.adj d'.adj h1 h1'
  have : d.edge = d'.edge := by
    rw [Dart.edge, Dart.edge, Sym2.mk, Sym2.mk]
    have := Sym2.eq_iff.mp key
    rw [Sym2.eq_iff] at *
    rcases this with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨Subtype.ext a, Subtype.ext b⟩
    · exact Or.inr ⟨Subtype.ext a, Subtype.ext b⟩
  exact hd _ (List.mem_map_of_mem (f := Dart.edge) hd1)
    (this ▸ List.mem_map_of_mem (f := Dart.edge) hd1')

lemma supp_lift_nodup (hpq : p ≠ q) (hp : (∀ zZx zZy zZy2, zZx ≠ zZy → zZx ≠ zZy2 → G.Adj p zZx → G.Adj p zZy → G.Adj p zZy2 → zZx ≠ q → zZy ≠ q → zZy2 ≠ q → zZy = zZy2)) (hq : (∀ zZx zZy zZy2, zZx ≠ zZy → zZx ≠ zZy2 → G.Adj q zZx → G.Adj q zZy → G.Adj q zZy2 → zZx ≠ p → zZy ≠ p → zZy2 ≠ p → zZy = zZy2))
    {u v : {v : V // v ≠ p ∧ v ≠ q}} (w : ((Classical.choose supp_ex G p q)).Walk u v) (hw : w.IsTrail) :
    ((w.darts.map fun d => (if G.Adj d.fst d.snd then [s((d.fst : V), (d.snd : V))] else if G.Adj d.fst p ∧ G.Adj d.snd p then [s((d.fst : V), p), s(p, (d.snd : V))] else [s((d.fst : V), q), s(q, (d.snd : V))])).flatten).Nodup := by
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
    have hw' : w.IsTrail := hw.of_cons
    rw [Walk.isTrail_cons] at hw
    simp only [Walk.darts_cons, List.map_cons, List.flatten_cons]
    rw [List.nodup_append]
    refine ⟨imgL_nodup h, ih hw', ?_⟩
    intro e he e' he' hee
    subst hee
    obtain ⟨d', hd', h1'⟩ := mem_flatten_darts w he'
    have key := imgL_mem_eq hpq hp hq h d'.adj he h1'
    apply hw.2
    have : s(a, b) = d'.edge := by
      rw [Dart.edge, Sym2.mk]
      rw [Sym2.eq_iff] at key ⊢
      rcases key with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inl ⟨Subtype.ext x, Subtype.ext y⟩
      · exact Or.inr ⟨Subtype.ext x, Subtype.ext y⟩
    rw [this]; exact List.mem_map_of_mem (f := Dart.edge) hd'

end Supp3
end Q36

namespace Q36
open SimpleGraph
section SuppEC
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]


variable {p q x1 x2 y1 y2 : V}

namespace SuppData
variable (D : (G.Adj p q ∧ (∀ zZz, G.Adj p zZz ↔ zZz = q ∨ zZz = x1 ∨ zZz = x2) ∧ (∀ zZz, G.Adj q zZz ↔ zZz = p ∨ zZz = y1 ∨ zZz = y2) ∧ x1 ≠ x2 ∧ y1 ≠ y2 ∧ ¬ G.Adj x1 x2 ∧ ¬ G.Adj y1 y2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ y1 ≠ p ∧ y2 ≠ p ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2))
include D

lemma px1 : G.Adj p x1 := (D.2.1 x1).2 (Or.inr (Or.inl rfl))
lemma px2 : G.Adj p x2 := (D.2.1 x2).2 (Or.inr (Or.inr rfl))
lemma qy1 : G.Adj q y1 := (D.2.2.1 y1).2 (Or.inr (Or.inl rfl))
lemma qy2 : G.Adj q y2 := (D.2.2.1 y2).2 (Or.inr (Or.inr rfl))
lemma x1p : x1 ≠ p := (SuppData.px1 D).ne.symm
lemma x2p : x2 ≠ p := (SuppData.px2 D).ne.symm
lemma y1q : y1 ≠ q := (SuppData.qy1 D).ne.symm
lemma y2q : y2 ≠ q := (SuppData.qy2 D).ne.symm
lemma pq : p ≠ q := D.1.ne

lemma twoP : (∀ zZx zZy zZy2, zZx ≠ zZy → zZx ≠ zZy2 → G.Adj p zZx → G.Adj p zZy → G.Adj p zZy2 → zZx ≠ q → zZy ≠ q → zZy2 ≠ q → zZy = zZy2) := by
  intro x y y' hxy hxy' hx hy hy' hxq hyq hy'q
  rcases (D.2.1 x).1 hx with h | h | h <;> rcases (D.2.1 y).1 hy with h' | h' | h' <;>
    rcases (D.2.1 y').1 hy' with h'' | h'' | h'' <;> subst_vars <;> simp_all

lemma twoQ : (∀ zZx zZy zZy2, zZx ≠ zZy → zZx ≠ zZy2 → G.Adj q zZx → G.Adj q zZy → G.Adj q zZy2 → zZx ≠ p → zZy ≠ p → zZy2 ≠ p → zZy = zZy2) := by
  intro x y y' hxy hxy' hx hy hy' hxq hyq hy'q
  rcases (D.2.2.1 x).1 hx with h | h | h <;> rcases (D.2.2.1 y).1 hy with h' | h' | h' <;>
    rcases (D.2.2.1 y').1 hy' with h'' | h'' | h'' <;> subst_vars <;> simp_all

lemma supp_adj_iff (u v : {v : V // v ≠ p ∧ v ≠ q}) :
    ((Classical.choose supp_ex G p q)).Adj u v ↔ G.Adj u v ∨ s((u : V), v) = s(x1, x2) ∨ s((u : V), v) = s(y1, y2) := by
  have u1 := u.2.1; have u2 := u.2.2; have v1 := v.2.1; have v2 := v.2.2
  simp only [supp_adj]
  constructor
  · rintro (h | ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact Or.inl h
    · right; left
      rcases (D.2.1 u).1 h1.symm with h | h | h <;> rcases (D.2.1 v).1 h2.symm with h' | h' | h' <;>
        simp_all [Sym2.eq_swap]
    · right; right
      rcases (D.2.2.1 u).1 h1.symm with h | h | h <;> rcases (D.2.2.1 v).1 h2.symm with h' | h' | h' <;>
        simp_all [Sym2.eq_swap]
  · rintro (h | h | h)
    · exact Or.inl h
    · right
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨D.2.2.2.1, Or.inl ⟨(SuppData.px1 D).symm, (SuppData.px2 D).symm⟩⟩
      · exact ⟨D.2.2.2.1.symm, Or.inl ⟨(SuppData.px2 D).symm, (SuppData.px1 D).symm⟩⟩
    · right
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨D.2.2.2.2.1, Or.inr ⟨(SuppData.qy1 D).symm, (SuppData.qy2 D).symm⟩⟩
      · exact ⟨D.2.2.2.2.1.symm, Or.inr ⟨(SuppData.qy2 D).symm, (SuppData.qy1 D).symm⟩⟩

end SuppData
end SuppEC
end Q36

namespace Q36
open SimpleGraph
section CutX
variable {V : Type*} {G : SimpleGraph V}

lemma cross_iff {Z : Set V} {a b : V} (h : s(a, b) ∈ {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}) : (a ∈ Z ↔ b ∉ Z) := by
  obtain ⟨_, x, y, he, hx, hy⟩ := h
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨fun _ => hy, fun _ => hx⟩
  · exact ⟨fun h => absurd h hy, fun h => absurd hx h⟩

lemma mem_cutE_iff' {Z : Set V} {a b : V} (h : G.Adj a b) (hc : a ∈ Z ↔ b ∉ Z) :
    s(a, b) ∈ {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} := by
  by_cases ha : a ∈ Z
  · exact ⟨h, a, b, rfl, ha, hc.1 ha⟩
  · have hb : b ∈ Z := by by_contra hb; exact ha (hc.2 hb)
    exact ⟨h, b, a, Sym2.eq_swap, hb, ha⟩

lemma logicB {a b pz : Prop} (r : Prop) (hpz : pz ↔ (a ∧ b) ∨ ((a ↔ ¬b) ∧ r))
    (c1 : pz ↔ ¬a) (c2 : pz ↔ ¬b) : False := by
  tauto

lemma logicB' {a b pz : Prop} (r : Prop) (hpz : pz ↔ (a ∧ b) ∨ ((a ↔ ¬b) ∧ r))
    (c1 : pz ↔ ¬a) : (a ↔ ¬b) := by
  tauto

lemma logicB2 {a b pz : Prop} (r : Prop) (hpz : pz ↔ (a ∧ b) ∨ ((a ↔ ¬b) ∧ r))
    (c : (pz ↔ ¬a) ∨ (pz ↔ ¬b)) : (a ↔ ¬b) := by
  tauto

lemma logicD {a b c d pz qz : Prop} (hp : pz ↔ (a ∧ b) ∨ ((a ↔ ¬b) ∧ (c ∧ d)))
    (hq : qz ↔ (c ∧ d) ∨ ((c ↔ ¬d) ∧ (a ∧ b))) (h : pz ↔ ¬qz) :
    (pz ∧ a ∧ b ∧ ¬c ∧ ¬d) ∨ (qz ∧ c ∧ d ∧ ¬a ∧ ¬b) := by
  tauto

lemma enat_aux {g c d : ℕ∞} (h1 : g ≤ c + d) (h2 : c < 3) (h3 : d ≤ 1) (h4 : 4 ≤ g) : False := by
  have hc : c ≠ ⊤ := ne_top_of_lt h2
  have hd : d ≠ ⊤ := ne_top_of_le_ne_top (by simp) h3
  lift c to ℕ using hc
  lift d to ℕ using hd
  have hg : g ≠ ⊤ := ne_top_of_le_ne_top (by simp) h1
  lift g to ℕ using hg
  norm_cast at *
  omega

lemma enat_aux0 {g c : ℕ∞} (h1 : g ≤ c + 0) (h2 : c < 3) (h4 : 3 ≤ g) : False := by
  rw [add_zero] at h1
  exact absurd (h4.trans h1) (not_le.2 h2)

end CutX
end Q36

namespace Q36
open SimpleGraph
section SuppEC2
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p q x1 x2 y1 y2 : V}

open Classical in
theorem supp_isEdgeConnected (D : (G.Adj p q ∧ (∀ zZz, G.Adj p zZz ↔ zZz = q ∨ zZz = x1 ∨ zZz = x2) ∧ (∀ zZz, G.Adj q zZz ↔ zZz = p ∨ zZz = y1 ∨ zZz = y2) ∧ x1 ≠ x2 ∧ y1 ≠ y2 ∧ ¬ G.Adj x1 x2 ∧ ¬ G.Adj y1 y2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ y1 ≠ p ∧ y2 ≠ p ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2)) (hG : G.IsEdgeConnected 3)
    (hnt : ∀ Z : Set V, p ∈ Z → x1 ∈ Z → x2 ∈ Z → q ∉ Z → y1 ∉ Z → y2 ∉ Z →
      4 ≤ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard) :
    ((Classical.choose supp_ex G p q)).IsEdgeConnected 3 := by
  rw [isEdgeConnected_iff_cut] at hG ⊢
  intro Z hZ hZc
  by_contra hlt
  push Not at hlt
  let W : Set V := Subtype.val '' Z
  have memW : ∀ (v : V) (hv : v ≠ p ∧ v ≠ q), v ∈ W ↔ (⟨v, hv⟩ : {v : V // v ≠ p ∧ v ≠ q}) ∈ Z := by
    intro v hv
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro h; exact ⟨_, h, rfl⟩
  have pW : p ∉ W := by rintro ⟨w, _, h⟩; exact w.2.1 h
  have qW : q ∉ W := by rintro ⟨w, _, h⟩; exact w.2.2 h
  let Pin := x1 ∈ W ∧ x2 ∈ W
  let Qin := y1 ∈ W ∧ y2 ∈ W
  let Psp := (x1 ∈ W ↔ x2 ∉ W)
  let Qsp := (y1 ∈ W ↔ y2 ∉ W)
  let pZ := Pin ∨ (Psp ∧ Qin)
  let qZ := Qin ∨ (Qsp ∧ Pin)
  let Z' : Set V := W ∪ {v | v = p ∧ pZ} ∪ {v | v = q ∧ qZ}
  have memZ' : ∀ v, v ≠ p → v ≠ q → (v ∈ Z' ↔ v ∈ W) := by
    intro v h1 h2
    simp [Z', h1, h2]
  have pZ' : p ∈ Z' ↔ pZ := by simp [Z', pW, (SuppData.pq D)]
  have qZ' : q ∈ Z' ↔ qZ := by simp [Z', qW, (SuppData.pq D).symm]

  let C := {zZe | zZe ∈ (((Classical.choose supp_ex G p q))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}
  let MC := Sym2.map Subtype.val '' C
  have hMC : MC.encard = C.encard :=
    (Sym2.map.injective Subtype.val_injective).injOn.encard_image
  let A := MC ∩ G.edgeSet
  let Bs := MC ∩ {s(x1, x2)}
  let Cs := MC ∩ {s(y1, y2)}
  have hABC : A.encard + Bs.encard + Cs.encard ≤ MC.encard := by
    rw [← Set.encard_union_eq, ← Set.encard_union_eq]
    · exact Set.encard_le_encard (by
        rintro e ((h | h) | h) <;> exact h.1)
    · rw [Set.disjoint_left]
      rintro e (h | h) h'
      · have := h'.2; simp only [Set.mem_singleton_iff] at this; subst this
        exact D.2.2.2.2.2.2.1 h.2
      · have h1 := h.2; have h2 := h'.2
        simp only [Set.mem_singleton_iff] at h1 h2
        rw [h1] at h2
        rcases Sym2.eq_iff.mp h2 with ⟨h, _⟩ | ⟨h, _⟩
        · exact D.2.2.2.2.2.2.2.2.2.2.2.1 h
        · exact D.2.2.2.2.2.2.2.2.2.2.2.2.1 h
    · rw [Set.disjoint_left]
      rintro e h h'
      have := h'.2; simp only [Set.mem_singleton_iff] at this; subst this
      exact D.2.2.2.2.2.1 h.2
  let B := {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z' : Set _) ∧ zZy ∉ (Z' : Set _)} ∩ {s(p, x1), s(p, x2)}
  let Cq := {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z' : Set _) ∧ zZy ∉ (Z' : Set _)} ∩ {s(q, y1), s(q, y2)}
  let Dd := {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z' : Set _) ∧ zZy ∉ (Z' : Set _)} ∩ {s(p, q)}
  have sub : {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z' : Set _) ∧ zZy ∉ (Z' : Set _)} ⊆ A ∪ B ∪ Cq ∪ Dd := by
    intro e he
    obtain ⟨hadj, u, v, rfl, hu, hv⟩ := he
    have hadj' : G.Adj u v := hadj
    have he : s(u, v) ∈ {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z' : Set _) ∧ zZy ∉ (Z' : Set _)} := ⟨hadj, u, v, rfl, hu, hv⟩
    by_cases up : u = p
    · subst up
      rcases (D.2.1 v).1 hadj' with rfl | rfl | rfl
      · exact Or.inr ⟨he, rfl⟩
      · exact Or.inl (Or.inl (Or.inr ⟨he, by simp⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨he, by simp⟩))
    by_cases vp : v = p
    · subst vp
      rcases (D.2.1 u).1 hadj'.symm with rfl | rfl | rfl
      · exact Or.inr ⟨he, by simp [Sym2.eq_swap]⟩
      · exact Or.inl (Or.inl (Or.inr ⟨he, by simp [Sym2.eq_swap]⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨he, by simp [Sym2.eq_swap]⟩))
    by_cases uq : u = q
    · subst uq
      rcases (D.2.2.1 v).1 hadj' with rfl | rfl | rfl
      · exact absurd rfl vp
      · exact Or.inl (Or.inr ⟨he, by simp⟩)
      · exact Or.inl (Or.inr ⟨he, by simp⟩)
    by_cases vq : v = q
    · subst vq
      rcases (D.2.2.1 u).1 hadj'.symm with rfl | rfl | rfl
      · exact absurd rfl up
      · exact Or.inl (Or.inr ⟨he, by simp [Sym2.eq_swap]⟩)
      · exact Or.inl (Or.inr ⟨he, by simp [Sym2.eq_swap]⟩)
    refine Or.inl (Or.inl (Or.inl ⟨⟨s(⟨u, up, uq⟩, ⟨v, vp, vq⟩), ?_, rfl⟩, hadj⟩))
    refine ⟨((SuppData.supp_adj_iff D) _ _).2 (Or.inl hadj'), _, _, rfl, ?_, ?_⟩
    · exact (memW u _).1 ((memZ' u up uq).1 hu)
    · exact fun h => hv ((memZ' v vp vq).2 ((memW v _).2 h))
  have x1Z := memZ' x1 (SuppData.x1p D) D.2.2.2.2.2.2.2.1
  have x2Z := memZ' x2 (SuppData.x2p D) D.2.2.2.2.2.2.2.2.1
  have y1Z := memZ' y1 D.2.2.2.2.2.2.2.2.2.1 (SuppData.y1q D)
  have y2Z := memZ' y2 D.2.2.2.2.2.2.2.2.2.2.1 (SuppData.y2q D)
  have hB1 : B.encard ≤ 1 := by
    rw [Set.encard_le_one_iff]
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha' hb'
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    all_goals first | rfl | exfalso
    all_goals
      have c1 := cross_iff ha; have c2 := cross_iff hb
      rw [pZ'] at c1 c2
      first | rw [x1Z] at c1 | rw [x2Z] at c1
      first | rw [x1Z] at c2 | rw [x2Z] at c2
      first | exact logicB (a := x1 ∈ W) (b := x2 ∈ W) Qin Iff.rfl c1 c2 | exact logicB (a := x1 ∈ W) (b := x2 ∈ W) Qin Iff.rfl c2 c1
  have hC1 : Cq.encard ≤ 1 := by
    rw [Set.encard_le_one_iff]
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha' hb'
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    all_goals first | rfl | exfalso
    all_goals
      have c1 := cross_iff ha; have c2 := cross_iff hb
      rw [qZ'] at c1 c2
      first | rw [y1Z] at c1 | rw [y2Z] at c1
      first | rw [y1Z] at c2 | rw [y2Z] at c2
      first | exact logicB (a := y1 ∈ W) (b := y2 ∈ W) Pin Iff.rfl c1 c2 | exact logicB (a := y1 ∈ W) (b := y2 ∈ W) Pin Iff.rfl c2 c1
  have hBs : B.Nonempty → s(x1, x2) ∈ MC := by
    rintro ⟨e, he, he'⟩
    have hsp : x1 ∈ W ↔ x2 ∉ W := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he'
      rcases he' with rfl | rfl
      · have c1 := cross_iff he; rw [pZ', x1Z] at c1
        exact logicB2 (a := x1 ∈ W) (b := x2 ∈ W) Qin Iff.rfl (Or.inl c1)
      · have c1 := cross_iff he; rw [pZ', x2Z] at c1
        exact logicB2 (a := x1 ∈ W) (b := x2 ∈ W) Qin Iff.rfl (Or.inr c1)
    refine ⟨s(⟨x1, (SuppData.x1p D), D.2.2.2.2.2.2.2.1⟩, ⟨x2, (SuppData.x2p D), D.2.2.2.2.2.2.2.2.1⟩), ?_, by simp⟩
    refine mem_cutE_iff' (((SuppData.supp_adj_iff D) _ _).2 (Or.inr (Or.inl rfl))) ?_
    rw [← memW, ← memW]; exact hsp
  have hCs : Cq.Nonempty → s(y1, y2) ∈ MC := by
    rintro ⟨e, he, he'⟩
    have hsp : y1 ∈ W ↔ y2 ∉ W := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he'
      rcases he' with rfl | rfl
      · have c1 := cross_iff he; rw [qZ', y1Z] at c1
        exact logicB2 (a := y1 ∈ W) (b := y2 ∈ W) Pin Iff.rfl (Or.inl c1)
      · have c1 := cross_iff he; rw [qZ', y2Z] at c1
        exact logicB2 (a := y1 ∈ W) (b := y2 ∈ W) Pin Iff.rfl (Or.inr c1)
    refine ⟨s(⟨y1, D.2.2.2.2.2.2.2.2.2.1, (SuppData.y1q D)⟩, ⟨y2, D.2.2.2.2.2.2.2.2.2.2.1, (SuppData.y2q D)⟩), ?_, by simp⟩
    refine mem_cutE_iff' (((SuppData.supp_adj_iff D) _ _).2 (Or.inr (Or.inr rfl))) ?_
    rw [← memW, ← memW]; exact hsp
  have hBB : B.encard ≤ Bs.encard := by
    rcases B.eq_empty_or_nonempty with h | h
    · simp [h]
    · exact hB1.trans (Set.one_le_encard_iff_nonempty.2 ⟨_, hBs h, rfl⟩)
  have hCC : Cq.encard ≤ Cs.encard := by
    rcases Cq.eq_empty_or_nonempty with h | h
    · simp [h]
    · exact hC1.trans (Set.one_le_encard_iff_nonempty.2 ⟨_, hCs h, rfl⟩)
  have hD1 : Dd.encard ≤ 1 := (Set.encard_le_encard Set.inter_subset_right).trans (by simp)
  have hsum : ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z' : Set _) ∧ zZy ∉ (Z' : Set _)}).encard ≤ C.encard + Dd.encard := by
    clear_value A B Cq Dd Bs Cs MC
    calc ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z' : Set _) ∧ zZy ∉ (Z' : Set _)}).encard ≤ (A ∪ B ∪ Cq ∪ Dd).encard := Set.encard_le_encard sub
      _ ≤ A.encard + B.encard + Cq.encard + Dd.encard := by
          have e1 := Set.encard_union_le (A ∪ B ∪ Cq) Dd
          have e2 := Set.encard_union_le (A ∪ B) Cq
          have e3 := Set.encard_union_le A B
          calc _ ≤ (A ∪ B ∪ Cq).encard + Dd.encard := e1
            _ ≤ ((A ∪ B).encard + Cq.encard) + Dd.encard := by gcongr
            _ ≤ _ := by gcongr
      _ ≤ A.encard + Bs.encard + Cs.encard + Dd.encard := by gcongr
      _ ≤ C.encard + Dd.encard := by rw [← hMC]; gcongr
  obtain ⟨z, hz⟩ := hZ
  obtain ⟨z', hz'⟩ := hZc
  have hz1 : z.1 ∈ Z' := Or.inl (Or.inl ⟨z, hz, rfl⟩)
  have hz2 : z'.1 ∉ Z' := by
    rw [memZ' _ z'.2.1 z'.2.2, memW _ z'.2]; exact hz'
  have h3 := hG Z' ⟨_, hz1⟩ ⟨_, hz2⟩
  rcases Dd.eq_empty_or_nonempty with h | h
  · rw [h, Set.encard_empty] at hsum
    exact enat_aux0 hsum hlt h3
  · obtain ⟨e, he, he'⟩ := h
    rw [Set.mem_singleton_iff] at he'; subst he'
    have c := cross_iff he
    rw [pZ', qZ'] at c
    rcases logicD (a := x1 ∈ W) (b := x2 ∈ W) (c := y1 ∈ W) (d := y2 ∈ W) Iff.rfl Iff.rfl c with
      ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
    · have := hnt Z' (pZ'.2 h0) (x1Z.2 h1) (x2Z.2 h2) (fun h => ?_) (fun h => h3 (y1Z.1 h))
        (fun h => h4 (y2Z.1 h))
      · exact enat_aux hsum hlt hD1 this
      · rw [qZ'] at h; exact (c.1 h0) h
    · have := hnt Z'ᶜ (fun h => ?_) (fun h => h3 (x1Z.1 h)) (fun h => h4 (x2Z.1 h))
        (fun h => h (qZ'.2 h0)) (fun h => h (y1Z.2 h1)) (fun h => h (y2Z.2 h2))
      · rw [cutE_compl] at this
        exact enat_aux hsum hlt hD1 this
      · have h' : p ∈ Z' := by simpa using h
        rw [pZ'] at h'; exact (c.1 h') h0

end SuppEC2
end Q36

namespace Q36
open SimpleGraph
section SuppCubic
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p q x1 x2 y1 y2 : V}

lemma supp_nbr_image (D : (G.Adj p q ∧ (∀ zZz, G.Adj p zZz ↔ zZz = q ∨ zZz = x1 ∨ zZz = x2) ∧ (∀ zZz, G.Adj q zZz ↔ zZz = p ∨ zZz = y1 ∨ zZz = y2) ∧ x1 ≠ x2 ∧ y1 ≠ y2 ∧ ¬ G.Adj x1 x2 ∧ ¬ G.Adj y1 y2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ y1 ≠ p ∧ y2 ≠ p ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2)) (u : {v : V // v ≠ p ∧ v ≠ q}) :
    Subtype.val '' ((Classical.choose supp_ex G p q)).neighborSet u = {w | w ≠ p ∧ w ≠ q ∧
      (G.Adj u w ∨ s((u : V), w) = s(x1, x2) ∨ s((u : V), w) = s(y1, y2))} := by
  ext w
  constructor
  · rintro ⟨w', hw', rfl⟩
    exact ⟨w'.2.1, w'.2.2, ((SuppData.supp_adj_iff D) u w').1 hw'⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨w, h1, h2⟩, ((SuppData.supp_adj_iff D) u ⟨w, h1, h2⟩).2 h3, rfl⟩

lemma nbr_case_x [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) {u o h k y1 y2 : V} (hp : G.Adj u h) (hno : ¬ G.Adj u o)
    (huo : u ≠ o) (hy1 : u ≠ y1) (hy2 : u ≠ y2) (hk : ¬ G.Adj u k) (hok : o ≠ k) (hoh : o ≠ h)
    (S : Set V) (hS : ∀ w, w ∈ S ↔ w ≠ h ∧ w ≠ k ∧
      (G.Adj u w ∨ s(u, w) = s(u, o) ∨ s(u, w) = s(y1, y2))) :
    S.ncard = 3 := by
  have : S = insert o (G.neighborSet u \ {h}) := by
    ext w
    rw [hS]
    simp only [Set.mem_insert_iff, Set.mem_diff, mem_neighborSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w1, w2, w3 | w3 | w3⟩
      · exact Or.inr ⟨w3, w1⟩
      · left; rcases Sym2.eq_iff.mp w3 with ⟨_, h⟩ | ⟨h, h'⟩
        · exact h
        · rw [h', h]
      · exfalso; rcases Sym2.eq_iff.mp w3 with ⟨h, _⟩ | ⟨h, _⟩
        · exact hy1 h
        · exact hy2 h
    · rintro (rfl | ⟨w1, w2⟩)
      · exact ⟨hoh, hok, Or.inr (Or.inl rfl)⟩
      · exact ⟨w2, fun h => hk (h ▸ w1), Or.inl w1⟩
  rw [this, Set.ncard_insert_of_notMem (fun h => hno h.1) (Set.toFinite _),
    Set.ncard_diff_singleton_of_mem (s := G.neighborSet u) hp, hG u]

theorem supp_cubic [Finite V] (D : (G.Adj p q ∧ (∀ zZz, G.Adj p zZz ↔ zZz = q ∨ zZz = x1 ∨ zZz = x2) ∧ (∀ zZz, G.Adj q zZz ↔ zZz = p ∨ zZz = y1 ∨ zZz = y2) ∧ x1 ≠ x2 ∧ y1 ≠ y2 ∧ ¬ G.Adj x1 x2 ∧ ¬ G.Adj y1 y2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ y1 ≠ p ∧ y2 ≠ p ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2)) (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) :
    (∀ zZv, ((((Classical.choose supp_ex G p q))).neighborSet zZv).ncard = 3) := by
  intro u
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  have hc := fun w => Set.ext_iff.mp (supp_nbr_image D u) w
  simp only [Set.mem_setOf_eq] at hc
  have u1 := u.2.1; have u2 := u.2.2
  have ex : s(x1, x2) = s(x2, x1) := Sym2.eq_swap
  have ey : s(y1, y2) = s(y2, y1) := Sym2.eq_swap
  have nq : ∀ {z}, z ≠ p → z ≠ y1 → z ≠ y2 → ¬ G.Adj z q := fun h1 h2 h3 h =>
    by rcases (D.2.2.1 _).1 h.symm with h | h | h <;> contradiction
  have np : ∀ {z}, z ≠ q → z ≠ x1 → z ≠ x2 → ¬ G.Adj z p := fun h1 h2 h3 h =>
    by rcases (D.2.1 _).1 h.symm with h | h | h <;> contradiction
  by_cases a1 : (u : V) = x1
  · rw [a1] at hc
    exact nbr_case_x hG (SuppData.px1 D).symm D.2.2.2.2.2.1 D.2.2.2.1 D.2.2.2.2.2.2.2.2.2.2.2.1 D.2.2.2.2.2.2.2.2.2.2.2.2.1 (nq (SuppData.x1p D) D.2.2.2.2.2.2.2.2.2.2.2.1 D.2.2.2.2.2.2.2.2.2.2.2.2.1) D.2.2.2.2.2.2.2.2.1 (SuppData.x2p D) _ hc
  by_cases a2 : (u : V) = x2
  · rw [a2] at hc
    exact nbr_case_x hG (SuppData.px2 D).symm (fun h => D.2.2.2.2.2.1 h.symm) D.2.2.2.1.symm D.2.2.2.2.2.2.2.2.2.2.2.2.2.1 D.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (nq (SuppData.x2p D) D.2.2.2.2.2.2.2.2.2.2.2.2.2.1 D.2.2.2.2.2.2.2.2.2.2.2.2.2.2) D.2.2.2.2.2.2.2.1 (SuppData.x1p D) _ (fun w => by rw [hc, ex])
  by_cases a3 : (u : V) = y1
  · rw [a3] at hc
    refine nbr_case_x hG (SuppData.qy1 D).symm D.2.2.2.2.2.2.1 D.2.2.2.2.1 (Ne.symm D.2.2.2.2.2.2.2.2.2.2.2.1) (Ne.symm D.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (np (SuppData.y1q D) (Ne.symm D.2.2.2.2.2.2.2.2.2.2.2.1) (Ne.symm D.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) D.2.2.2.2.2.2.2.2.2.2.1 (SuppData.y2q D) _ (fun w => by rw [hc]; tauto)
  by_cases a4 : (u : V) = y2
  · rw [a4] at hc
    refine nbr_case_x hG (SuppData.qy2 D).symm (fun h => D.2.2.2.2.2.2.1 h.symm) D.2.2.2.2.1.symm (Ne.symm D.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (Ne.symm D.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (np (SuppData.y2q D) (Ne.symm D.2.2.2.2.2.2.2.2.2.2.2.2.1) (Ne.symm D.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) D.2.2.2.2.2.2.2.2.2.1 (SuppData.y1q D) _
      (fun w => by rw [hc, ey]; tauto)
  have : Subtype.val '' ((Classical.choose supp_ex G p q)).neighborSet u = G.neighborSet u := by
    ext w
    rw [hc, mem_neighborSet]
    constructor
    · rintro ⟨_, _, h | h | h⟩
      · exact h
      · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
      · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
    · intro h
      refine ⟨fun e => np u2 a1 a2 (e ▸ h), fun e => nq u1 a3 a4 (e ▸ h), Or.inl h⟩
  rw [this, hG u]

end SuppCubic
end Q36

namespace Q36
open SimpleGraph
section Frame
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

open Classical in

theorem etr_ex.{u} : ∃ f : ∀ {V : Type u} (X : Set V), Sym2 V → Sym2 (Option X) ⊕ Sym2 (Option ↥(Xᶜ)),
    ∀ {V : Type u} (X : Set V) (e : Sym2 V), f X e =
      @ite _ (∀ v ∈ e, v ∉ X) (Classical.propDecidable _) (Sum.inr (Sym2.map ((fun v => (@dite (Option ↥(Xᶜ)) (v ∈ Xᶜ) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)))) e))
        (Sum.inl (Sym2.map ((fun v => (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)))) e)) :=
  ⟨fun X e => @ite _ (∀ v ∈ e, v ∉ X) (Classical.propDecidable _) (Sum.inr (Sym2.map ((fun v => (@dite (Option ↥(Xᶜ)) (v ∈ Xᶜ) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)))) e))
        (Sum.inl (Sym2.map ((fun v => (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)))) e)), fun _ _ => rfl⟩

theorem etr_eq {X : Set V} {e : Sym2 V} : Classical.choose etr_ex X e =
      @ite _ (∀ v ∈ e, v ∉ X) (Classical.propDecidable _) (Sum.inr (Sym2.map ((fun v => (@dite (Option ↥(Xᶜ)) (v ∈ Xᶜ) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)))) e))
        (Sum.inl (Sym2.map ((fun v => (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)))) e)) :=
  Classical.choose_spec etr_ex X e


lemma etr_inl {e : Sym2 V} {v : V} (hv : v ∈ e) (hX : v ∈ X) :
    (Classical.choose etr_ex X e) = Sum.inl (Sym2.map ((fun v => (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)))) e) := by
  rw [etr_eq]; rw [if_neg]; push Not; exact ⟨v, hv, hX⟩

lemma etr_inr {e : Sym2 V} (h : ∀ v ∈ e, v ∉ X) :
    (Classical.choose etr_ex X e) = Sum.inr (Sym2.map ((fun v => (@dite (Option ↥(Xᶜ)) (v ∈ Xᶜ) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)))) e) := by
  rw [etr_eq]; rw [if_pos h]

lemma liftH_in {a b : X} (w : ((Classical.choose contr_ex G X)).Walk (some a) (some b)) (hw : none ∉ w.support) :
    ∃ r : G.Walk a b, (∀ v ∈ r.support, v ∈ X) ∧ (∀ v ∈ r.support, (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) ∈ w.support) ∧
      r.edges.map ((fun e => (Classical.choose etr_ex X e))) = w.edges.map Sum.inl := by
  obtain ⟨r, hs, hX, he⟩ := lift_walk w a b rfl rfl hw
  refine ⟨r, hX, fun v hv => hs ▸ List.mem_map_of_mem hv, ?_⟩
  rw [← he, List.map_map]
  apply List.map_congr_left
  intro e hemem
  induction e using Sym2.ind with
  | h t u =>
    exact etr_inl (Sym2.mem_mk_left t u) (hX t (r.fst_mem_support_of_mem_edges hemem))

lemma liftK_in {a b : (Xᶜ : Set V)} (w : ((Classical.choose contr_ex G Xᶜ)).Walk (some a) (some b))
    (hw : none ∉ w.support) :
    ∃ r : G.Walk a b, (∀ v ∈ r.support, v ∉ X) ∧ (∀ v ∈ r.support, (@dite (Option ↥(Xᶜ)) (v ∈ Xᶜ) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) ∈ w.support) ∧
      r.edges.map ((fun e => (Classical.choose etr_ex X e))) = w.edges.map Sum.inr := by
  obtain ⟨r, hs, hX, he⟩ := lift_walk w a b rfl rfl hw
  refine ⟨r, hX, fun v hv => hs ▸ List.mem_map_of_mem hv, ?_⟩
  rw [← he, List.map_map]
  apply List.map_congr_left
  intro e hemem
  induction e using Sym2.ind with
  | h t u =>
    apply etr_inr
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hX v (r.fst_mem_support_of_mem_edges hemem)
    · exact hX v (r.snd_mem_support_of_mem_edges hemem)

lemma etr_cut {b : X} {c : V} (hc : c ∉ X) :
    (Classical.choose etr_ex X (s((b : V), c))) = Sum.inl s(some b, none) := by
  rw [etr_inl (Sym2.mem_mk_left _ _) b.2, Sym2.map_pair_eq, collapse_val, collapse_of_not_mem hc]

lemma liftH_out {a : X} (w : ((Classical.choose contr_ex G X)).Walk (some a) none) (hw : w.IsPath) :
    ∃ (b : X) (c : V), c ∉ X ∧ G.Adj b c ∧ s(some b, none) ∈ w.edges ∧
      ∃ r : G.Walk a c, (∀ v ∈ r.support, v ∈ X ∨ v = c) ∧
        (∀ v ∈ r.support, (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) ∈ w.support) ∧
        r.edges.map ((fun e => (Classical.choose etr_ex X e))) = w.edges.map Sum.inl := by
  obtain ⟨z, h, q, _, hnq, rfl⟩ := path_split_last (by simp) w hw
  cases z with
  | none => exact absurd h contr_adj_nn
  | some b =>
    obtain ⟨c, hc, hbc⟩ := contr_adj_sn.mp h
    obtain ⟨r, hX, hs, he⟩ := liftH_in q hnq
    refine ⟨b, c, hc, hbc, by simp [Walk.edges_concat], r.concat hbc, ?_, ?_, ?_⟩
    · intro v hv
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact Or.inl (hX v hv)
      · exact Or.inr rfl
    · intro v hv
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rw [Walk.support_concat, List.mem_append, List.mem_singleton]
      rcases hv with hv | rfl
      · exact Or.inl (hs v hv)
      · exact Or.inr (collapse_of_not_mem hc)
    · rw [Walk.edges_concat, Walk.edges_concat, List.concat_eq_append, List.concat_eq_append,
        List.map_append, List.map_append, he, List.map_singleton, List.map_singleton, etr_cut hc]

lemma liftH_into {a : X} (w : ((Classical.choose contr_ex G X)).Walk none (some a)) (hw : w.IsPath) :
    ∃ (b : X) (c : V), c ∉ X ∧ G.Adj b c ∧ s(some b, none) ∈ w.edges ∧
      ∃ r : G.Walk c a, (∀ v ∈ r.support, v ∈ X ∨ v = c) ∧
        (∀ v ∈ r.support, (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) ∈ w.support) ∧
        r.edges.map ((fun e => (Classical.choose etr_ex X e))) = w.edges.map Sum.inl := by
  obtain ⟨b, c, hc, hbc, hm, r, hX, hs, he⟩ := liftH_out w.reverse hw.reverse
  refine ⟨b, c, hc, hbc, by simpa using hm, r.reverse, by simpa using hX, by simpa using hs, ?_⟩
  rw [Walk.edges_reverse, List.map_reverse, he, Walk.edges_reverse, List.map_reverse,
    List.reverse_reverse]

lemma liftH_thru {a b : X} (w : ((Classical.choose contr_ex G X)).Walk (some a) (some b)) (hw : w.IsPath)
    (hn : none ∈ w.support) :
    ∃ (b1 b2 : X) (c1 c2 : V), b1 ≠ b2 ∧ c1 ∉ X ∧ c2 ∉ X ∧ G.Adj b1 c1 ∧ G.Adj b2 c2 ∧
      s(some b1, none) ∈ w.edges ∧ s(some b2, none) ∈ w.edges ∧
      ∀ W : G.Walk c1 c2, ∃ r : G.Walk a b, (∀ v ∈ r.support, (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) ∈ w.support ∨ v ∈ W.support) ∧
        (∀ v ∈ r.support, v ∈ X ∨ v ∈ W.support) ∧
        (r.edges.map ((fun e => (Classical.choose etr_ex X e)))).Perm (w.edges.map Sum.inl ++ W.edges.map ((fun e => (Classical.choose etr_ex X e)))) := by
  classical
  have hsp := w.take_spec hn
  obtain ⟨b1, c1, hc1, hb1, hm1, r1, hX1, hs1, he1⟩ := liftH_out _ (hw.takeUntil hn)
  obtain ⟨b2, c2, hc2, hb2, hm2, r2, hX2, hs2, he2⟩ := liftH_into _ (hw.dropUntil hn)
  have hwe : w.edges = (w.takeUntil none hn).edges ++ (w.dropUntil none hn).edges := by
    conv_lhs => rw [← hsp]
    rw [Walk.edges_append]
  have hnd : (w.edges).Nodup := hw.isTrail.edges_nodup
  refine ⟨b1, b2, c1, c2, ?_, hc1, hc2, hb1, hb2, ?_, ?_, ?_⟩
  · rintro rfl
    rw [hwe, List.nodup_append] at hnd
    exact hnd.2.2 _ hm1 _ hm2 rfl
  · rw [hwe]; exact List.mem_append_left _ hm1
  · rw [hwe]; exact List.mem_append_right _ hm2
  · intro W
    refine ⟨r1.append (W.append r2), ?_, ?_, ?_⟩
    · intro v hv
      rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hv
      rcases hv with hv | hv | hv
      · exact Or.inl (w.support_takeUntil_subset hn (hs1 v hv))
      · exact Or.inr hv
      · exact Or.inl (w.support_dropUntil_subset hn (hs2 v hv))
    · intro v hv
      rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hv
      rcases hv with hv | hv | hv
      · rcases hX1 v hv with h | rfl
        · exact Or.inl h
        · exact Or.inr W.start_mem_support
      · exact Or.inr hv
      · rcases hX2 v hv with h | rfl
        · exact Or.inl h
        · exact Or.inr W.end_mem_support
    · rw [Walk.edges_append, Walk.edges_append, List.map_append, List.map_append, he1, he2, hwe,
        List.map_append, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm

lemma liftK_from {d : (Xᶜ : Set V)} (w : ((Classical.choose contr_ex G Xᶜ)).Walk none (some d)) (hw : w.IsPath) :
    ∃ c : (Xᶜ : Set V), ((Classical.choose contr_ex G Xᶜ)).Adj none (some c) ∧ s(none, some c) ∈ w.edges ∧
      ∃ r : G.Walk c d, (∀ v ∈ r.support, v ∉ X) ∧
        (∀ v ∈ r.support, (@dite (Option ↥(Xᶜ)) (v ∈ Xᶜ) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) ∈ w.support) ∧
        r.edges.map ((fun e => (Classical.choose etr_ex X e))) = w.edges.tail.map Sum.inr := by
  match w, hw with
  | .cons (v := none) h _, _ => exact absurd h contr_adj_nn
  | .cons (v := some c) h rest, hw =>
    have hn : none ∉ rest.support := by
      have := hw.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at this
      exact this.1
    obtain ⟨r, hX, hs, he⟩ := liftK_in rest hn
    exact ⟨c, h, by simp, r, hX, fun v hv => by simp [hs v hv], by simpa using he⟩

end Frame
end Q36

namespace Q36
open SimpleGraph
section Cut3
variable {V : Type*} {G : SimpleGraph V}

lemma enat_aux2 {a : ℕ∞} {b : ℕ∞} (h1 : a + 2 ≤ b) (h2 : b ≤ 3) (h3 : 3 ≤ a + 1) : False := by
  have hb : b ≠ ⊤ := ne_top_of_le_ne_top (by simp) h2
  lift b to ℕ using hb
  have ha : a ≠ ⊤ := fun h => by rw [h] at h1; simp at h1
  lift a to ℕ using ha
  norm_cast at *
  omega

theorem cut3_uniq [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) (hc : G.IsEdgeConnected 3) {X : Set V}
    (h3 : ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3) {x' : V} (hx' : x' ∈ X) :
    ∀ x ∈ X, x ≠ x' → ∀ y z, y ∉ X → z ∉ X → G.Adj x y → G.Adj x z → y = z := by
  intro x hx hxx' y z hy hz hxy hxz
  by_contra hyz
  rw [isEdgeConnected_iff_cut] at hc
  let Z := X \ {x}
  have hZ := hc Z ⟨x', hx', hxx'.symm⟩ ⟨y, fun h => hy h.1⟩
  have sub : {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ⊆ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)} \ {s(x, y), s(x, z)}) ∪
      (fun w => s(x, w)) '' (G.neighborSet x ∩ X) := by
    rintro e ⟨he, u, v, rfl, ⟨hu, hux⟩, hv⟩
    simp only [Set.mem_singleton_iff] at hux
    by_cases hvx : v = x
    · subst hvx
      exact Or.inr ⟨u, ⟨he.symm, hu⟩, Sym2.eq_swap⟩
    · have hvX : v ∉ X := fun h => hv ⟨h, hvx⟩
      refine Or.inl ⟨⟨he, u, v, rfl, hu, hvX⟩, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
      tauto
  have hB : ({s(x, y), s(x, z)} : Set (Sym2 V)) ⊆ {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)} := by
    rintro e (rfl | rfl)
    · exact ⟨hxy, x, y, rfl, hx, hy⟩
    · exact ⟨hxz, x, z, rfl, hx, hz⟩
  have hB2 : ({s(x, y), s(x, z)} : Set (Sym2 V)).encard = 2 := by
    rw [Set.encard_pair]
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hyz h
    · exact hz (h ▸ hx)
  have hdiff := Set.encard_diff_add_encard_of_subset hB
  rw [hB2] at hdiff
  have hN := nbr_split_le hG x (Z := X) (W := {y, z}) (by
    rw [Set.disjoint_left]; rintro v hv (rfl | rfl) <;> contradiction)
  have hN2 : G.neighborSet x ∩ {y, z} = {y, z} := by
    rw [Set.inter_eq_right]; rintro v (rfl | rfl) <;> assumption
  rw [hN2, Set.encard_pair hyz] at hN
  have h1 : (G.neighborSet x ∩ X).encard ≤ 1 := by
    have hf : (G.neighborSet x ∩ X).encard ≠ ⊤ := Set.encard_ne_top_iff.mpr (Set.toFinite _)
    generalize (G.neighborSet x ∩ X).encard = t at *
    lift t to ℕ using hf
    norm_cast at *
    omega
  have hcut : ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard ≤ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)} \ {s(x, y), s(x, z)}).encard + 1 :=
    (Set.encard_le_encard sub).trans ((Set.encard_union_le _ _).trans
      (add_le_add le_rfl ((Set.encard_image_le _ _).trans h1)))
  have := hZ.trans hcut
  exact enat_aux2 (a := ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)} \ {s(x, y), s(x, z)}).encard) (b := ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard)
    hdiff.le h3 this

theorem cut3_uniq' [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) (hc : G.IsEdgeConnected 3) {X : Set V}
    (h3 : ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3) {a b : V} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    ∀ x ∈ X, ∀ y z, y ∉ X → z ∉ X → G.Adj x y → G.Adj x z → y = z := by
  intro x hx
  by_cases h : x = a
  · exact cut3_uniq hG hc h3 hb x hx (h ▸ hab)
  · exact cut3_uniq hG hc h3 ha x hx h

open Classical in
lemma bdry_encard {X : Set V}
    (huniq : ∀ x ∈ X, ∀ y z, y ∉ X → z ∉ X → G.Adj x y → G.Adj x z → y = z) :
    ({zZx | zZx ∈ (X : Set _) ∧ ∃ zZy, zZy ∉ (X : Set _) ∧ G.Adj zZx zZy}).encard = ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard := by
  let out : V → V := fun x => if h : ∃ y, y ∉ X ∧ G.Adj x y then Classical.choose h else x
  have hout : ∀ x ∈ {zZx | zZx ∈ (X : Set _) ∧ ∃ zZy, zZy ∉ (X : Set _) ∧ G.Adj zZx zZy}, out x ∉ X ∧ G.Adj x (out x) := fun x hx => by
    simp only [out, dif_pos hx.2]
    exact Classical.choose_spec hx.2
  let φ : V → Sym2 V := fun x => s(x, out x)
  have himg : φ '' {zZx | zZx ∈ (X : Set _) ∧ ∃ zZy, zZy ∉ (X : Set _) ∧ G.Adj zZx zZy} = {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)} := by
    ext e
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hout x hx).2, x, out x, rfl, hx.1, (hout x hx).1⟩
    · rintro ⟨he, u, v, rfl, hu, hv⟩
      have hub : u ∈ {zZx | zZx ∈ (X : Set _) ∧ ∃ zZy, zZy ∉ (X : Set _) ∧ G.Adj zZx zZy} := ⟨hu, v, hv, he⟩
      refine ⟨u, hub, ?_⟩
      simp only [φ]
      rw [huniq u hu (out u) v (hout u hub).1 hv (hout u hub).2 he]
  have hinj : Set.InjOn φ ({zZx | zZx ∈ (X : Set _) ∧ ∃ zZy, zZy ∉ (X : Set _) ∧ G.Adj zZx zZy}) := by
    intro x hx x' hx' h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact absurd (h1 ▸ hx.1) (hout x' hx').1
  rw [← himg, hinj.encard_image]

theorem nt3cut_contr [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) (hc : G.IsEdgeConnected 3) {X : Set V}
    (h3 : ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3) {a b c d : V} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b)
    (hcX : c ∉ X) (hdX : d ∉ X) (hcd : c ≠ d) :
    (∀ zZv, ((((Classical.choose contr_ex G X))).neighborSet zZv).ncard = 3) ∧ ((Classical.choose contr_ex G X)).IsEdgeConnected 3 ∧
      (∀ zZv, ((((Classical.choose contr_ex G Xᶜ))).neighborSet zZv).ncard = 3) ∧ ((Classical.choose contr_ex G Xᶜ)).IsEdgeConnected 3 := by
  have u1 := cut3_uniq' hG hc h3 ha hb hab
  have h3' : ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Xᶜ : Set _) ∧ zZy ∉ (Xᶜ : Set _)}).encard ≤ 3 := by rw [cutE_compl]; exact h3
  have u2 := cut3_uniq' hG hc h3' (X := Xᶜ) hcX hdX hcd
  have u2' : ∀ x ∈ Xᶜ, ∀ y z, y ∉ Xᶜ → z ∉ Xᶜ → G.Adj x y → G.Adj x z → y = z := u2
  have hc3 := hc
  rw [isEdgeConnected_iff_cut] at hc3
  have hge := hc3 X ⟨a, ha⟩ ⟨c, hcX⟩
  have hcut : ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard = 3 := le_antisymm h3 (by exact_mod_cast hge)
  have hb1 : ({zZx | zZx ∈ (X : Set _) ∧ ∃ zZy, zZy ∉ (X : Set _) ∧ G.Adj zZx zZy}).ncard = 3 := by
    have := bdry_encard u1
    rw [hcut, ← Set.Finite.cast_ncard_eq (Set.toFinite _)] at this
    exact_mod_cast this
  have hb2 : ({zZx | zZx ∈ (Xᶜ : Set _) ∧ ∃ zZy, zZy ∉ (Xᶜ : Set _) ∧ G.Adj zZx zZy}).ncard = 3 := by
    have := bdry_encard u2'
    rw [cutE_compl, hcut, ← Set.Finite.cast_ncard_eq (Set.toFinite _)] at this
    exact_mod_cast this
  refine ⟨contr_cubic hG u1 hb1, contr_isEdgeConnected hc ⟨c, hcX⟩ u1,
    contr_cubic hG u2' hb2, contr_isEdgeConnected hc ⟨a, by simpa using ha⟩ u2'⟩

end Cut3
end Q36

namespace Q36
open SimpleGraph
section Link
variable {V : Type*} {G : SimpleGraph V}



variable {A : Set V} {s1 t1 s2 t2 : V}

lemma Link2.swap (h : (∃ (zZP : G.Walk s1 t1) (zZQ : G.Walk s2 t2), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _))) : (∃ (zZP : G.Walk s2 t2) (zZQ : G.Walk s1 t1), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) := by
  obtain ⟨P, Q, hn, h1, h2⟩ := h
  exact ⟨Q, P, List.nodup_append_comm.mp hn, h2, h1⟩

lemma Link2.rev1 (h : (∃ (zZP : G.Walk s1 t1) (zZQ : G.Walk s2 t2), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _))) : (∃ (zZP : G.Walk t1 s1) (zZQ : G.Walk s2 t2), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) := by
  obtain ⟨P, Q, hn, h1, h2⟩ := h
  refine ⟨P.reverse, Q, ?_, by simpa using h1, h2⟩
  rw [Walk.edges_reverse]
  exact (List.Perm.append_right _ (List.reverse_perm _)).nodup_iff.mpr hn

lemma Link2.rev2 (h : (∃ (zZP : G.Walk s1 t1) (zZQ : G.Walk s2 t2), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _))) : (∃ (zZP : G.Walk s1 t1) (zZQ : G.Walk t2 s2), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) :=
  (Link2.swap (Link2.rev1 (Link2.swap h)))

lemma Link2.paths [DecidableEq V] (h : (∃ (zZP : G.Walk s1 t1) (zZQ : G.Walk s2 t2), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _))) :
    ∃ (P : G.Walk s1 t1) (Q : G.Walk s2 t2), P.IsPath ∧ Q.IsPath ∧ (P.edges ++ Q.edges).Nodup ∧
      (∀ v ∈ P.support, v ∉ A) ∧ ∀ v ∈ Q.support, v ∉ A := by
  obtain ⟨P, Q, hn, h1, h2⟩ := h
  refine ⟨P.bypass, Q.bypass, P.bypass_isPath, Q.bypass_isPath, ?_,
    fun v hv => h1 v (P.support_bypass_subset hv), fun v hv => h2 v (Q.support_bypass_subset hv)⟩
  rw [List.nodup_append] at hn ⊢
  refine ⟨P.bypass_isPath.isTrail.edges_nodup, Q.bypass_isPath.isTrail.edges_nodup, ?_⟩
  intro e he e' he' hee
  exact hn.2.2 e (P.edges_bypass_subset he) e' (Q.edges_bypass_subset he') hee

lemma nodup_of_trace {X : Set V} {L : List (Sym2 V)} {A : List (Sym2 (Option X))}
    {B : List (Sym2 (Option (Xᶜ : Set V)))}
    (h : (L.map ((fun e => (Classical.choose etr_ex X e)))).Perm (A.map Sum.inl ++ B.map Sum.inr)) (hA : A.Nodup) (hB : B.Nodup) :
    L.Nodup := by
  apply List.Nodup.of_map ((fun e => (Classical.choose etr_ex X e)))
  rw [h.nodup_iff, List.nodup_append]
  refine ⟨hA.map Sum.inl_injective, hB.map Sum.inr_injective, ?_⟩
  intro x hx y hy hxy
  simp only [List.mem_map] at hx hy
  obtain ⟨_, _, rfl⟩ := hx
  obtain ⟨_, _, rfl⟩ := hy
  simp at hxy

lemma map_collapse_inj {X : Set V} {e e' : Sym2 V} (h : ∀ v ∈ e, v ∈ X) (h' : ∀ v ∈ e', v ∈ X)
    (heq : Sym2.map ((fun v => (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)))) e = Sym2.map ((fun v => (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)))) e') : e = e' := by
  induction e using Sym2.ind with
  | h a b =>
  induction e' using Sym2.ind with
  | h c d =>
    have ha := h a (Sym2.mem_mk_left _ _); have hb := h b (Sym2.mem_mk_right _ _)
    have hc := h' c (Sym2.mem_mk_left _ _); have hd := h' d (Sym2.mem_mk_right _ _)
    simp only [Sym2.map_pair_eq, collapse_of_mem ha, collapse_of_mem hb, collapse_of_mem hc,
      collapse_of_mem hd, Sym2.eq_iff, Option.some.injEq, Subtype.mk.injEq] at heq
    rw [Sym2.eq_iff]; exact heq

lemma trace_outside {X : Set V} {a b : V} (W : G.Walk a b) (hW : ∀ v ∈ W.support, v ∉ X)
    (hn : W.edges.Nodup) :
    ∃ B : List (Sym2 (Option (Xᶜ : Set V))), W.edges.map ((fun e => (Classical.choose etr_ex X e))) = B.map Sum.inr ∧ B.Nodup := by
  have hin : ∀ e ∈ W.edges, ∀ v ∈ e, v ∉ X := by
    intro e he v hv
    exact hW v (W.mem_support_of_mem_edges he hv)
  refine ⟨W.edges.map (Sym2.map ((fun v => (@dite (Option ↥(Xᶜ)) (v ∈ Xᶜ) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none))))), ?_, ?_⟩
  · rw [List.map_map]
    exact List.map_congr_left (fun e he => etr_inr (hin e he))
  · refine hn.map_on ?_
    intro e he e' he' heq
    exact map_collapse_inj (fun v hv => hin e he v hv) (fun v hv => hin e' he' v hv) heq

end Link
end Q36

namespace Q36
open SimpleGraph
section NT3
variable {V : Type*} {G : SimpleGraph V} {X : Set V}


lemma four_nbrs {W : Type*} {H : SimpleGraph W} (hH : (∀ zZv, (H.neighborSet zZv).ncard = 3)) {v b1 b2 b3 b4 : W}
    (h1 : H.Adj b1 v) (h2 : H.Adj b2 v) (h3 : H.Adj b3 v) (h4 : H.Adj b4 v)
    (d12 : b1 ≠ b2) (d13 : b1 ≠ b3) (d14 : b1 ≠ b4) (d23 : b2 ≠ b3) (d24 : b2 ≠ b4)
    (d34 : b3 ≠ b4) : False := by
  have hs : ({b1, b2, b3, b4} : Set W) ⊆ H.neighborSet v := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
    · exact h4.symm
  have hfin : (H.neighborSet v).Finite := by
    by_contra hinf
    have := hH v
    rw [Set.Infinite.ncard hinf] at this
    exact absurd this (by norm_num)
  have h4' : ({b1, b2, b3, b4} : Set W).encard = 4 := by
    rw [Set.encard_insert_of_notMem (by simp [d12, d13, d14]),
      Set.encard_insert_of_notMem (by simp [d23, d24]),
      Set.encard_insert_of_notMem (by simp [d34]), Set.encard_singleton]
    norm_num
  have h3' : (H.neighborSet v).encard = 3 := by
    rw [← hfin.cast_ncard_eq, hH v]; rfl
  have := Set.encard_le_encard hs
  rw [h4', h3'] at this
  exact absurd this (by norm_num)

lemma two_thru {W : Type*} {H : SimpleGraph W} (hH : (∀ zZv, (H.neighborSet zZv).ncard = 3)) {v b1 b2 b3 b4 : W}
    {l1 l2 : List (Sym2 W)} (hn : (l1 ++ l2).Nodup)
    (h1 : H.Adj b1 v) (h2 : H.Adj b2 v) (h3 : H.Adj b3 v) (h4 : H.Adj b4 v)
    (d12 : b1 ≠ b2) (d34 : b3 ≠ b4) (m1 : s(b1, v) ∈ l1) (m2 : s(b2, v) ∈ l1)
    (m3 : s(b3, v) ∈ l2) (m4 : s(b4, v) ∈ l2) : False := by
  rw [List.nodup_append] at hn
  have dis : ∀ x y, s(x, v) ∈ l1 → s(y, v) ∈ l2 → x ≠ y := by
    rintro x y hx hy rfl
    exact hn.2.2 _ hx _ hy rfl
  exact four_nbrs hH h1 h2 h3 h4 d12 (dis _ _ m1 m3) (dis _ _ m1 m4) (dis _ _ m2 m3)
    (dis _ _ m2 m4) d34

namespace NT3
variable [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd))
include D

lemma uniq : ∀ x ∈ X, ∀ y z, y ∉ X → z ∉ X → G.Adj x y → G.Adj x z → y = z := by
  obtain ⟨a, b, ha, hb, hab⟩ := D.2.2.2.1
  exact cut3_uniq' D.1 D.2.1 D.2.2.1 ha hb hab

lemma compl : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Xᶜ : Set _) ∧ zZy ∉ (Xᶜ : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ Xᶜ ∧ zZb ∈ Xᶜ ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ Xᶜ ∧ zZd ∉ Xᶜ ∧ zZc ≠ zZd) := by
  obtain ⟨a, b, ha, hb, hab⟩ := D.2.2.2.1
  obtain ⟨c, d, hc, hd, hcd⟩ := D.2.2.2.2
  exact ⟨D.1, D.2.1, by rw [cutE_compl]; exact D.2.2.1, ⟨c, d, hc, hd, hcd⟩,
    ⟨a, b, by simpa using ha, by simpa using hb, hab⟩⟩

lemma props : (∀ zZv, ((((Classical.choose contr_ex G X))).neighborSet zZv).ncard = 3) ∧ ((Classical.choose contr_ex G X)).IsEdgeConnected 3 ∧
    (∀ zZv, ((((Classical.choose contr_ex G Xᶜ))).neighborSet zZv).ncard = 3) ∧ ((Classical.choose contr_ex G Xᶜ)).IsEdgeConnected 3 := by
  obtain ⟨a, b, ha, hb, hab⟩ := D.2.2.2.1
  obtain ⟨c, d, hc, hd, hcd⟩ := D.2.2.2.2
  exact nt3cut_contr D.1 D.2.1 D.2.2.1 ha hb hab hc hd hcd

lemma inside {p q : V} (hp : p ∈ X) (hq : q ∈ X) :
    ∃ W : G.Walk p q, W.IsPath ∧ ∀ v ∈ W.support, v ∈ X := by
  classical
  obtain ⟨hHc, hHe, -, -⟩ := (NT3.props D)
  obtain ⟨r, hr⟩ := reach_avoid_one hHc hHe (p := none) (x := some ⟨p, hp⟩) (y := some ⟨q, hq⟩)
    (by simp) (by simp)
  obtain ⟨W, hX, -, -⟩ := liftH_in r hr
  exact ⟨W.bypass, W.bypass_isPath, fun v hv => hX v (W.support_bypass_subset hv)⟩

lemma inside_avoid {p q a : V} (hp : p ∈ X) (hq : q ∈ X) (ha : a ∈ X) (hpa : p ≠ a)
    (hqa : q ≠ a) : ∃ W : G.Walk p q, W.IsPath ∧ ∀ v ∈ W.support, v ∈ X ∧ v ≠ a := by
  classical
  obtain ⟨hHc, hHe, -, -⟩ := (NT3.props D)
  obtain ⟨r, hr1, hr2⟩ := reach_avoid_two hHc hHe (p := none) (q := some ⟨a, ha⟩)
    (x := some ⟨p, hp⟩) (y := some ⟨q, hq⟩) (by simp) (by simp) (by simpa using hpa) (by simp)
    (by simpa using hqa)
  obtain ⟨W, hX, hs, -⟩ := liftH_in r hr1
  refine ⟨W.bypass, W.bypass_isPath, fun v hv => ⟨hX v (W.support_bypass_subset hv), ?_⟩⟩
  rintro rfl
  have := hs v (W.support_bypass_subset hv)
  rw [collapse_of_mem ha] at this
  exact hr2 this

end NT3
end NT3
end Q36

namespace Q36
open SimpleGraph
section Lift2
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma avoid_of_lift {A : Set V} {A' : Set (Option X)} {w : List (Option X)} {S T : List V}
    (hA : ∀ v (h : v ∈ X), v ∈ A → some ⟨v, h⟩ ∈ A') (hw : ∀ z ∈ w, z ∉ A')
    (h1 : ∀ v ∈ S, (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) ∈ w ∨ v ∈ T) (h2 : ∀ v ∈ S, v ∈ X ∨ v ∈ T)
    (hT : ∀ v ∈ T, v ∉ A) : ∀ v ∈ S, v ∉ A := by
  intro v hv hvA
  rcases h2 v hv with hX | hT'
  · rcases h1 v hv with h | h
    · rw [collapse_of_mem hX] at h
      exact hw _ h (hA v hX hvA)
    · exact hT v h hvA
  · exact hT v hT' hvA

lemma perm_aux {α : Type*} (a b c : List α) : ((a ++ b) ++ c).Perm ((a ++ c) ++ b) := by
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append_left a List.perm_append_comm

theorem lift_link2 [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) {A : Set V} {A' : Set (Option X)} {s1 t1 s2 t2 : X}
    (hL : (∃ (zZP : (((Classical.choose contr_ex G X))).Walk ((some s1)) ((some t1))) (zZQ : (((Classical.choose contr_ex G X))).Walk ((some s2)) ((some t2))), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A' : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (A' : Set _)))
    (hA : ∀ v (h : v ∈ X), v ∈ A → some ⟨v, h⟩ ∈ A')
    (hconn : none ∉ A' → ∀ c1 c2 : V, c1 ∉ X → c2 ∉ X → ∃ W : G.Walk c1 c2, W.edges.Nodup ∧
      (∀ v ∈ W.support, v ∉ X) ∧ ∀ v ∈ W.support, v ∉ A) :
    (∃ (zZP : G.Walk s1 t1) (zZQ : G.Walk s2 t2), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) := by
  classical
  obtain ⟨P, Q, hP, hQ, hn, hPA, hQA⟩ := (Link2.paths hL)
  have hHc := (NT3.props D).1
  by_cases n1 : none ∈ P.support <;> by_cases n2 : none ∈ Q.support
  · exfalso
    obtain ⟨b1, b2, c1, c2, d12, hc1, hc2, a1, a2, m1, m2, -⟩ := liftH_thru P hP n1
    obtain ⟨b3, b4, c3, c4, d34, hc3, hc4, a3, a4, m3, m4, -⟩ := liftH_thru Q hQ n2
    exact two_thru hHc hn (contr_adj_sn.mpr ⟨c1, hc1, a1⟩) (contr_adj_sn.mpr ⟨c2, hc2, a2⟩)
      (contr_adj_sn.mpr ⟨c3, hc3, a3⟩) (contr_adj_sn.mpr ⟨c4, hc4, a4⟩)
      (by simpa using d12) (by simpa using d34) m1 m2 m3 m4
  · obtain ⟨b1, b2, c1, c2, -, hc1, hc2, -, -, -, -, hP'⟩ := liftH_thru P hP n1
    obtain ⟨W, hWn, hWX, hWA⟩ := hconn (fun h => hPA _ n1 h) c1 c2 hc1 hc2
    obtain ⟨rP, s1P, s2P, eP⟩ := hP' W
    obtain ⟨rQ, sQ, s1Q, eQ⟩ := liftH_in Q n2
    obtain ⟨B, hB, hBn⟩ := trace_outside W hWX hWn
    refine ⟨rP, rQ, ?_, avoid_of_lift hA hPA s1P s2P hWA,
      avoid_of_lift (T := []) hA hQA (fun v hv => Or.inl (s1Q v hv)) (fun v hv => Or.inl (sQ v hv))
        (by simp)⟩
    refine nodup_of_trace (A := P.edges ++ Q.edges) (B := B) ?_ hn hBn
    rw [List.map_append, eQ, List.map_append, ← hB]
    exact (eP.append_right _).trans (perm_aux _ _ _)
  · obtain ⟨b1, b2, c1, c2, -, hc1, hc2, -, -, -, -, hQ'⟩ := liftH_thru Q hQ n2
    obtain ⟨W, hWn, hWX, hWA⟩ := hconn (fun h => hQA _ n2 h) c1 c2 hc1 hc2
    obtain ⟨rQ, s1Q, s2Q, eQ⟩ := hQ' W
    obtain ⟨rP, sP, s1P, eP⟩ := liftH_in P n1
    obtain ⟨B, hB, hBn⟩ := trace_outside W hWX hWn
    refine ⟨rP, rQ, ?_, avoid_of_lift (T := []) hA hPA (fun v hv => Or.inl (s1P v hv))
        (fun v hv => Or.inl (sP v hv)) (by simp), avoid_of_lift hA hQA s1Q s2Q hWA⟩
    refine nodup_of_trace (A := P.edges ++ Q.edges) (B := B) ?_ hn hBn
    rw [List.map_append, eP, List.map_append, ← hB, List.append_assoc]
    exact eQ.append_left _
  · obtain ⟨rP, sP, s1P, eP⟩ := liftH_in P n1
    obtain ⟨rQ, sQ, s1Q, eQ⟩ := liftH_in Q n2
    refine ⟨rP, rQ, ?_, avoid_of_lift (T := []) hA hPA (fun v hv => Or.inl (s1P v hv))
        (fun v hv => Or.inl (sP v hv)) (by simp), avoid_of_lift (T := []) hA hQA
        (fun v hv => Or.inl (s1Q v hv)) (fun v hv => Or.inl (sQ v hv)) (by simp)⟩
    refine nodup_of_trace (A := P.edges ++ Q.edges) (B := []) ?_ hn List.nodup_nil
    rw [List.map_append, eP, eQ, List.map_append]
    simp


lemma L3_C3 [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G X)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G X)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _)))) {a x1 x2 x3 x4 : V} (ha : a ∉ X)
    (h1 : x1 ∈ X) (h2 : x2 ∈ X) (h3 : x3 ∈ X) (h4 : x4 ∈ X) : (∃ (zZP : G.Walk x1 x2) (zZQ : G.Walk x3 x4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({a}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({a}) : Set _)) :=
  lift_link2 (s1 := ⟨x1, h1⟩) (s2 := ⟨x3, h3⟩) (t1 := ⟨x2, h2⟩) (t2 := ⟨x4, h4⟩) D
    (hH none _ _ _ _ (by simp) (by simp) (by simp) (by simp))
    (fun v hv hva => absurd (hva ▸ hv) ha) (fun h => absurd rfl h)

lemma L3_C1 [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hK : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _)))) {a x1 x2 x3 x4 : V} (ha : a ∉ X)
    (h1 : x1 ∉ X) (h2 : x2 ∉ X) (h3 : x3 ∉ X) (h4 : x4 ∉ X) (n1 : x1 ≠ a) (n2 : x2 ≠ a)
    (n3 : x3 ≠ a) (n4 : x4 ≠ a) : (∃ (zZP : G.Walk x1 x2) (zZQ : G.Walk x3 x4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({a}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({a}) : Set _)) := by
  refine lift_link2 (X := Xᶜ) (s1 := ⟨x1, h1⟩) (s2 := ⟨x3, h3⟩) (t1 := ⟨x2, h2⟩) (t2 := ⟨x4, h4⟩)
    (NT3.compl D) (A' := {some ⟨a, ha⟩})
    (hK (some ⟨a, ha⟩) _ _ _ _ (by simpa using n1) (by simpa using n2) (by simpa using n3)
      (by simpa using n4)) ?_ ?_
  · intro v hv hva
    simp only [Set.mem_singleton_iff] at hva ⊢
    subst hva; rfl
  · intro _ c1 c2 hc1 hc2
    have hc1' : c1 ∈ X := by simpa using hc1
    have hc2' : c2 ∈ X := by simpa using hc2
    obtain ⟨W, hW, hWX⟩ := (NT3.inside D) hc1' hc2'
    refine ⟨W, hW.isTrail.edges_nodup, fun v hv => by simpa using hWX v hv, ?_⟩
    intro v hv hva
    simp only [Set.mem_singleton_iff] at hva
    subst hva
    exact ha (hWX _ hv)

lemma edges_disj_of_sides {p q r t : V} (P : G.Walk p q) (Q : G.Walk r t)
    (hP : ∀ v ∈ P.support, v ∈ X) (hQ : ∀ v ∈ Q.support, v ∉ X) (hPn : P.edges.Nodup)
    (hQn : Q.edges.Nodup) : (P.edges ++ Q.edges).Nodup := by
  rw [List.nodup_append]
  refine ⟨hPn, hQn, ?_⟩
  rintro e he e' he' rfl
  induction e using Sym2.ind with
  | h x y => exact hQ x (Q.fst_mem_support_of_mem_edges he') (hP x (P.fst_mem_support_of_mem_edges he))

lemma L3_C4 [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) {a x1 x2 x3 x4 : V} (ha : a ∉ X)
    (h1 : x1 ∈ X) (h2 : x2 ∈ X) (h3 : x3 ∉ X) (h4 : x4 ∉ X) (n3 : x3 ≠ a) (n4 : x4 ≠ a) :
    (∃ (zZP : G.Walk x1 x2) (zZQ : G.Walk x3 x4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({a}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({a}) : Set _)) := by
  obtain ⟨P, hP, hPX⟩ := (NT3.inside D) h1 h2
  obtain ⟨Q, hQ, hQX⟩ := NT3.inside_avoid (NT3.compl D) (p := x3) (q := x4) (a := a) h3 h4 ha n3 n4
  refine ⟨P, Q, edges_disj_of_sides P Q hPX (fun v hv => (hQX v hv).1) hP.isTrail.edges_nodup
    hQ.isTrail.edges_nodup, ?_, ?_⟩
  · intro v hv hva
    simp only [Set.mem_singleton_iff] at hva
    subst hva; exact ha (hPX _ hv)
  · intro v hv hva
    simp only [Set.mem_singleton_iff] at hva
    exact (hQX v hv).2 hva

end Lift2
end Q36

namespace Q36
open SimpleGraph
section FanB
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma trace_disj {a b c d : V} {p q r t : Option X} {r1 : G.Walk a b} {r2 : G.Walk c d}
    {w1 : ((Classical.choose contr_ex G X)).Walk p q} {w2 : ((Classical.choose contr_ex G X)).Walk r t}
    (h1 : r1.edges.map ((fun e => (Classical.choose etr_ex X e))) = w1.edges.map Sum.inl)
    (h2 : r2.edges.map ((fun e => (Classical.choose etr_ex X e))) = w2.edges.map Sum.inl)
    (hd : ∀ e ∈ w1.edges, e ∉ w2.edges) : ∀ e ∈ r1.edges, e ∉ r2.edges := by
  intro e he he'
  have m1 : (Classical.choose etr_ex X e) ∈ w1.edges.map Sum.inl := h1 ▸ List.mem_map_of_mem he
  have m2 : (Classical.choose etr_ex X e) ∈ w2.edges.map Sum.inl := h2 ▸ List.mem_map_of_mem he'
  rw [List.mem_map] at m1 m2
  obtain ⟨f, hf, hfe⟩ := m1
  obtain ⟨f', hf', hfe'⟩ := m2
  rw [← hfe', Sum.inl.injEq] at hfe
  exact hd f hf (hfe ▸ hf')

theorem fan_bdry [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) {x : V} (hx : x ∈ X) :
    ∃ R : ∀ β, β ∈ {zZx | zZx ∈ (X : Set _) ∧ ∃ zZy, zZy ∉ (X : Set _) ∧ G.Adj zZx zZy} → G.Walk x β,
      (∀ β hβ, (R β hβ).IsPath ∧ ∀ v ∈ (R β hβ).support, v ∈ X) ∧
      ∀ β hβ β' hβ', β ≠ β' → ∀ e ∈ (R β hβ).edges, e ∉ (R β' hβ').edges := by
  classical
  obtain ⟨hHc, hHe, -, -⟩ := (NT3.props D)
  haveI : Fintype (Option X) := Fintype.ofFinite _
  obtain ⟨w, P, winj, wadj, hv, -, hdisj⟩ := fan3 hHe (s := some ⟨x, hx⟩) (v := none) (by simp)
  have hex : ∀ β (hβ : β ∈ {zZx | zZx ∈ (X : Set _) ∧ ∃ zZy, zZy ∉ (X : Set _) ∧ G.Adj zZx zZy}), ∃ i, w i = some ⟨β, hβ.1⟩ := by
    intro β hβ
    by_contra hno
    push Not at hno
    have hadj : ((Classical.choose contr_ex G X)).Adj (some ⟨β, hβ.1⟩) none := contr_adj_sn.mpr hβ.2
    exact four_nbrs hHc (wadj 0) (wadj 1) (wadj 2) hadj (winj.ne (by decide))
      (winj.ne (by decide)) (hno 0) (winj.ne (by decide)) (hno 1) (hno 2)
  have hlift : ∀ β (hβ : β ∈ {zZx | zZx ∈ (X : Set _) ∧ ∃ zZy, zZy ∉ (X : Set _) ∧ G.Adj zZx zZy}), ∃ r : G.Walk x β, (∀ v ∈ r.support, v ∈ X) ∧
      r.edges.map ((fun e => (Classical.choose etr_ex X e))) = (P (hex β hβ).choose).edges.map Sum.inl := by
    intro β hβ
    have hw := (hex β hβ).choose_spec
    obtain ⟨r, hX, -, he⟩ := liftH_in ((P (hex β hβ).choose).copy rfl hw) (by
      rw [Walk.support_copy]; exact hv _)
    exact ⟨r, hX, by rw [he, Walk.edges_copy]⟩
  refine ⟨fun β hβ => (hlift β hβ).choose.bypass, ?_, ?_⟩
  · intro β hβ
    refine ⟨Walk.bypass_isPath _, fun v hv => (hlift β hβ).choose_spec.1 v
      (Walk.support_bypass_subset _ hv)⟩
  · intro β hβ β' hβ' hne e he he'
    have hij : (hex β hβ).choose ≠ (hex β' hβ').choose := by
      intro h
      have := (hex β hβ).choose_spec
      rw [h, (hex β' hβ').choose_spec] at this
      simp only [Option.some.injEq, Subtype.mk.injEq] at this
      exact hne this.symm
    exact trace_disj (hlift β hβ).choose_spec.2 (hlift β' hβ').choose_spec.2
      (hdisj _ _ hij) e (Walk.edges_bypass_subset _ he) (Walk.edges_bypass_subset _ he')

end FanB
end Q36

namespace Q36
open SimpleGraph
section C2
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma trace_outside_list {L : List (Sym2 V)} (hin : ∀ e ∈ L, ∀ v ∈ e, v ∉ X) (hn : L.Nodup) :
    ∃ B : List (Sym2 (Option (Xᶜ : Set V))), L.map ((fun e => (Classical.choose etr_ex X e))) = B.map Sum.inr ∧ B.Nodup := by
  refine ⟨L.map (Sym2.map ((fun v => (@dite (Option ↥(Xᶜ)) (v ∈ Xᶜ) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none))))), ?_, ?_⟩
  · rw [List.map_map]
    exact List.map_congr_left (fun e he => etr_inr (hin e he))
  · refine hn.map_on ?_
    intro e he e' he' heq
    exact map_collapse_inj (fun v hv => hin e he v hv) (fun v hv => hin e' he' v hv) heq

lemma edges_out_of_support {a b : V} (W : G.Walk a b) (h : ∀ v ∈ W.support, v ∉ X) :
    ∀ e ∈ W.edges, ∀ v ∈ e, v ∉ X :=
  fun _ he v hv => h v (W.mem_support_of_mem_edges he hv)

lemma perm4 {α : Type*} [DecidableEq α] (r p q w : List α) :
    ((r ++ p) ++ (q ++ w)).Perm ((p ++ q) ++ (r ++ w)) :=
  List.perm_iff_count.mpr (fun x => by simp only [List.count_append]; omega)

lemma nodup3 {α : Type*} {l1 l2 l3 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup) (h3 : l3.Nodup)
    (d12 : ∀ e ∈ l1, e ∉ l2) (d13 : ∀ e ∈ l1, e ∉ l3) (d23 : ∀ e ∈ l2, e ∉ l3) :
    (l1 ++ l2 ++ l3).Nodup := by
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨h1, h2, fun a ha b hb hab => d12 a ha (hab ▸ hb)⟩, h3, ?_⟩
  intro a ha b hb hab
  subst hab
  rcases List.mem_append.mp ha with h | h
  · exact d13 a h hb
  · exact d23 a h hb

lemma L3_C2 [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hK : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _)))) {a x1 x2 x3 x4 : V} (ha : a ∉ X)
    (h1 : x1 ∈ X) (h2 : x2 ∉ X) (h3 : x3 ∉ X) (h4 : x4 ∉ X) (n2 : x2 ≠ a) (n3 : x3 ≠ a)
    (n4 : x4 ≠ a) : (∃ (zZP : G.Walk x1 x2) (zZQ : G.Walk x3 x4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({a}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({a}) : Set _)) := by
  classical
  obtain ⟨R, hRp, hRd⟩ := fan_bdry D h1
  have hL := hK (some ⟨a, ha⟩) none (some ⟨x2, h2⟩) (some ⟨x3, h3⟩) (some ⟨x4, h4⟩) (by simp)
    (by simpa using n2) (by simpa using n3) (by simpa using n4)
  obtain ⟨P, Q, hP, hQ, hn, hPA, hQA⟩ := (Link2.paths hL)
  obtain ⟨b, c, hc, hbc, hmb, rP, rPs, rPc, eP⟩ := liftH_into P hP
  have hcX : c ∈ X := by simpa using hc
  have hcb : c ∈ {zZx | zZx ∈ (X : Set _) ∧ ∃ zZy, zZy ∉ (X : Set _) ∧ G.Adj zZx zZy} := ⟨hcX, b, b.2, hbc.symm⟩
  have hA : ∀ v (h : v ∈ Xᶜ), v ∈ ({a} : Set V) →
      some ⟨v, h⟩ ∈ ({some ⟨a, ha⟩} : Set (Option (Xᶜ : Set V))) := by
    intro v hv hva; simp only [Set.mem_singleton_iff] at hva ⊢; subst hva; rfl
  have inX : ∀ v, v ∈ X → v ∉ ({a} : Set V) := by
    intro v hv hva; simp only [Set.mem_singleton_iff] at hva; subst hva; exact ha hv
  have aW1 : ∀ v ∈ ((R c hcb).append rP).support, v ∉ ({a} : Set V) := by
    intro v hv
    rw [Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv
    · exact inX v ((hRp c hcb).2 _ hv)
    · refine avoid_of_lift (X := Xᶜ) (T := [c]) hA hPA (fun v hv => Or.inl (rPc v hv)) ?_ ?_ v hv
      · intro v hv
        rcases rPs v hv with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])
      · intro v hv
        simp only [List.mem_singleton] at hv
        subst hv; exact inX _ hcX
  have outR : ∀ β hβ, ∀ v ∈ (R β hβ).support, v ∉ Xᶜ := fun β hβ v hv => by
    simpa using (hRp β hβ).2 v hv
  by_cases nQ : none ∈ Q.support
  · obtain ⟨b1, b2, c1, c2, d12, hc1, hc2, a1, a2, m1, m2, hQ'⟩ := liftH_thru Q hQ nQ
    have hc1X : c1 ∈ X := by simpa using hc1
    have hc2X : c2 ∈ X := by simpa using hc2
    have hc1b : c1 ∈ {zZx | zZx ∈ (X : Set _) ∧ ∃ zZy, zZy ∉ (X : Set _) ∧ G.Adj zZx zZy} := ⟨hc1X, b1, b1.2, a1.symm⟩
    have hc2b : c2 ∈ {zZx | zZx ∈ (X : Set _) ∧ ∃ zZy, zZy ∉ (X : Set _) ∧ G.Adj zZx zZy} := ⟨hc2X, b2, b2.2, a2.symm⟩
    have hdis : ∀ e ∈ P.edges, e ∉ Q.edges := by
      rw [List.nodup_append] at hn
      intro e he he'; exact hn.2.2 e he e he' rfl
    have bb1 : b ≠ b1 := by rintro rfl; exact hdis _ hmb m1
    have bb2 : b ≠ b2 := by rintro rfl; exact hdis _ hmb m2
    have cc : ∀ (β β' : (Xᶜ : Set V)) (γ γ' : V), γ ∈ X → G.Adj β γ → G.Adj β' γ' → β ≠ β' →
        γ ≠ γ' := by
      rintro β β' γ γ' hγ h h' hne rfl
      exact hne (Subtype.ext ((NT3.uniq D) γ hγ β β' β.2 β'.2 h.symm h'.symm))
    have cc1 := cc b b1 c c1 hcX hbc a1 bb1
    have cc2 := cc b b2 c c2 hcX hbc a2 bb2
    have c12 := cc b1 b2 c1 c2 hc1X a1 a2 d12
    let W := (R c1 hc1b).reverse.append (R c2 hc2b)
    obtain ⟨rQ, rQs1, rQs2, eQ⟩ := hQ' W
    have hWs : ∀ v ∈ W.support, v ∉ Xᶜ := by
      intro v hv
      simp only [W, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv
      rcases hv with hv | hv
      · exact outR _ _ v hv
      · exact outR _ _ v hv
    have hLn : ((R c hcb).edges ++ (R c1 hc1b).edges.reverse ++ (R c2 hc2b).edges).Nodup := by
      refine nodup3 (hRp c hcb).1.isTrail.edges_nodup
        (List.nodup_reverse.mpr (hRp c1 hc1b).1.isTrail.edges_nodup)
        (hRp c2 hc2b).1.isTrail.edges_nodup ?_ ?_ ?_
      · intro e he he'; rw [List.mem_reverse] at he'; exact hRd _ _ _ _ cc1 e he he'
      · intro e he he'; exact hRd _ _ _ _ cc2 e he he'
      · intro e he he'; rw [List.mem_reverse] at he; exact hRd _ _ _ _ c12 e he he'
    obtain ⟨B, hB, hBn⟩ := trace_outside_list (X := Xᶜ) (L := (R c hcb).edges ++
      (R c1 hc1b).edges.reverse ++ (R c2 hc2b).edges) (by
        intro e he v hv
        simp only [List.mem_append, List.mem_reverse] at he
        rcases he with (he | he) | he
        · exact edges_out_of_support _ (outR _ _) e he v hv
        · exact edges_out_of_support _ (outR _ _) e he v hv
        · exact edges_out_of_support _ (outR _ _) e he v hv) hLn
    refine ⟨(R c hcb).append rP, rQ, ?_, aW1, ?_⟩
    · refine nodup_of_trace (X := Xᶜ) (A := P.edges ++ Q.edges) (B := B) ?_ hn hBn
      rw [Walk.edges_append, List.map_append, List.map_append, eP]
      refine (List.Perm.append_left _ eQ).trans ?_
      have hW : W.edges = (R c1 hc1b).edges.reverse ++ (R c2 hc2b).edges := by
        simp [W, Walk.edges_append, Walk.edges_reverse]
      have hL : ((R c hcb).edges ++ (R c1 hc1b).edges.reverse ++ (R c2 hc2b).edges).map
          ((fun e => (Classical.choose etr_ex Xᶜ e))) = (R c hcb).edges.map ((fun e => (Classical.choose etr_ex Xᶜ e))) ++ W.edges.map ((fun e => (Classical.choose etr_ex Xᶜ e))) := by
        rw [hW]; simp [List.append_assoc]
      rw [← hB, hL, List.map_append]
      exact perm4 _ _ _ _
    · exact avoid_of_lift (X := Xᶜ) (T := W.support) hA hQA rQs1 rQs2
        (fun v hv => inX v (by simpa using hWs v hv))
  · obtain ⟨rQ, rQs, rQc, eQ⟩ := liftH_in Q nQ
    obtain ⟨B, hB, hBn⟩ := trace_outside (X := Xᶜ) (R c hcb) (outR _ _)
      (hRp c hcb).1.isTrail.edges_nodup
    refine ⟨(R c hcb).append rP, rQ, ?_, aW1, ?_⟩
    · refine nodup_of_trace (X := Xᶜ) (A := P.edges ++ Q.edges) (B := B) ?_ hn hBn
      rw [Walk.edges_append, List.map_append, List.map_append, eP, eQ, hB, List.append_assoc,
        ← List.map_append]
      exact List.perm_append_comm
    · exact avoid_of_lift (X := Xᶜ) (T := []) hA hQA (fun v hv => Or.inl (rQc v hv))
        (fun v hv => Or.inl (rQs v hv)) (by simp)

end C2
end Q36

namespace Q36
open SimpleGraph
section C56
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma perm5 {α : Type*} [DecidableEq α] (r1 p r2 q : List α) :
    ((r1 ++ p) ++ (r2 ++ q)).Perm ((p ++ q) ++ (r1 ++ r2)) :=
  List.perm_iff_count.mpr (fun x => by simp only [List.count_append]; omega)

lemma lift_in2 {s1 t1 s2 t2 : X} {A : Set (Option X)} (hA : none ∈ A)
    (hL : (∃ (zZP : (((Classical.choose contr_ex G X))).Walk ((some s1)) ((some t1))) (zZQ : (((Classical.choose contr_ex G X))).Walk ((some s2)) ((some t2))), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _))) :
    ∃ (r1 : G.Walk s1 t1) (r2 : G.Walk s2 t2), (r1.edges ++ r2.edges).Nodup ∧
      (∀ v ∈ r1.support, v ∈ X) ∧ (∀ v ∈ r2.support, v ∈ X) ∧
      (∀ v ∈ r1.support, (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) ∈ A → False) ∧ (∀ v ∈ r2.support, (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) ∈ A → False) := by
  obtain ⟨P, Q, hn, hPA, hQA⟩ := hL
  obtain ⟨r1, s1X, c1, e1⟩ := liftH_in P (fun h => hPA _ h hA)
  obtain ⟨r2, s2X, c2, e2⟩ := liftH_in Q (fun h => hQA _ h hA)
  refine ⟨r1, r2, ?_, s1X, s2X, fun v hv h => hPA _ (c1 v hv) h, fun v hv h => hQA _ (c2 v hv) h⟩
  apply List.Nodup.of_map ((fun e => (Classical.choose etr_ex X e)))
  rw [List.map_append, e1, e2, ← List.map_append]
  exact hn.map Sum.inl_injective

lemma L3_C5 [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G X)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G X)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _)))) (hK : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _))))
    {a x1 x2 x3 x4 : V} (ha : a ∉ X) (h1 : x1 ∈ X) (h2 : x2 ∉ X) (h3 : x3 ∈ X) (h4 : x4 ∉ X)
    (n2 : x2 ≠ a) (n4 : x4 ≠ a) : (∃ (zZP : G.Walk x1 x2) (zZQ : G.Walk x3 x4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({a}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({a}) : Set _)) := by
  classical
  have hL := hK (some ⟨a, ha⟩) none (some ⟨x2, h2⟩) none (some ⟨x4, h4⟩) (by simp)
    (by simpa using n2) (by simp) (by simpa using n4)
  obtain ⟨P, Q, hP, hQ, hn, hPA, hQA⟩ := (Link2.paths hL)
  obtain ⟨b, c, hc, hbc, hmb, rP, rPs, rPc, eP⟩ := liftH_into P hP
  obtain ⟨b', c', hc', hbc', hmb', rQ, rQs, rQc, eQ⟩ := liftH_into Q hQ
  have hcX : c ∈ X := by simpa using hc
  have hcX' : c' ∈ X := by simpa using hc'
  have bb : b ≠ b' := by
    rintro rfl
    rw [List.nodup_append] at hn
    exact hn.2.2 _ hmb _ hmb' rfl
  have cc : c ≠ c' := by
    rintro rfl
    exact bb (Subtype.ext ((NT3.uniq D) c hcX b b' b.2 b'.2 hbc.symm hbc'.symm))
  obtain ⟨r1, r2, hrn, r1X, r2X, -, -⟩ := lift_in2 (s1 := ⟨x1, h1⟩) (t1 := ⟨c, hcX⟩)
    (s2 := ⟨x3, h3⟩) (t2 := ⟨c', hcX'⟩) (Set.mem_singleton _)
    (hH none _ _ _ _ (by simp) (by simp) (by simp) (by simp))
  obtain ⟨B, hB, hBn⟩ := trace_outside_list (X := Xᶜ) (L := r1.edges ++ r2.edges) (by
    intro e he v hv
    rcases List.mem_append.mp he with he | he
    · simpa using r1X v (r1.mem_support_of_mem_edges he hv)
    · simpa using r2X v (r2.mem_support_of_mem_edges he hv)) hrn
  have hA : ∀ v (h : v ∈ Xᶜ), v ∈ ({a} : Set V) →
      some ⟨v, h⟩ ∈ ({some ⟨a, ha⟩} : Set (Option (Xᶜ : Set V))) := by
    intro v hv hva; simp only [Set.mem_singleton_iff] at hva ⊢; subst hva; rfl
  have inX : ∀ v, v ∈ X → v ∉ ({a} : Set V) := by
    intro v hv hva; simp only [Set.mem_singleton_iff] at hva; subst hva; exact ha hv
  refine ⟨r1.append rP, r2.append rQ, ?_, ?_, ?_⟩
  · refine nodup_of_trace (X := Xᶜ) (A := P.edges ++ Q.edges) (B := B) ?_ hn hBn
    rw [Walk.edges_append, Walk.edges_append, List.map_append, List.map_append, List.map_append,
      eP, eQ, ← hB, List.map_append, List.map_append]
    exact perm5 _ _ _ _
  · intro v hv
    rw [Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv
    · exact inX v (r1X v hv)
    · refine avoid_of_lift (X := Xᶜ) (T := [c]) hA hPA (fun v hv => Or.inl (rPc v hv)) ?_ ?_ v hv
      · intro v hv; rcases rPs v hv with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])
      · intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact inX _ hcX
  · intro v hv
    rw [Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv
    · exact inX v (r2X v hv)
    · refine avoid_of_lift (X := Xᶜ) (T := [c']) hA hQA (fun v hv => Or.inl (rQc v hv)) ?_ ?_ v hv
      · intro v hv; rcases rQs v hv with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])
      · intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact inX _ hcX'

lemma perm6 {α : Type*} [DecidableEq α] (r1 r2 p : List α) :
    (r1 ++ (r2 ++ p)).Perm (p ++ (r1 ++ r2)) :=
  List.perm_iff_count.mpr (fun x => by simp only [List.count_append]; omega)

lemma L3_C6 [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G X)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G X)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _))))
    {a x1 x2 x3 x4 : V} (ha : a ∉ X) (h1 : x1 ∈ X) (h2 : x2 ∈ X) (h3 : x3 ∈ X) (h4 : x4 ∉ X)
    (n4 : x4 ≠ a) : (∃ (zZP : G.Walk x1 x2) (zZQ : G.Walk x3 x4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({a}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({a}) : Set _)) := by
  classical
  obtain ⟨-, -, hKc, hKe⟩ := (NT3.props D)
  obtain ⟨r, hr⟩ := reach_avoid_one hKc hKe (p := some ⟨a, ha⟩) (x := none)
    (y := some ⟨x4, h4⟩) (by simp) (by simpa using n4)
  let P := r.bypass
  have hP : P.IsPath := r.bypass_isPath
  have hPA : ∀ v ∈ P.support, v ∉ ({some ⟨a, ha⟩} : Set (Option (Xᶜ : Set V))) := by
    intro v hv hva
    simp only [Set.mem_singleton_iff] at hva
    subst hva
    exact hr (r.support_bypass_subset hv)
  obtain ⟨b, c, hc, hbc, hmb, rP, rPs, rPc, eP⟩ := liftH_into P hP
  have hcX : c ∈ X := by simpa using hc
  obtain ⟨r1, r2, hrn, r1X, r2X, -, -⟩ := lift_in2 (s1 := ⟨x1, h1⟩) (t1 := ⟨x2, h2⟩)
    (s2 := ⟨x3, h3⟩) (t2 := ⟨c, hcX⟩) (Set.mem_singleton _)
    (hH none _ _ _ _ (by simp) (by simp) (by simp) (by simp))
  obtain ⟨B, hB, hBn⟩ := trace_outside_list (X := Xᶜ) (L := r1.edges ++ r2.edges) (by
    intro e he v hv
    rcases List.mem_append.mp he with he | he
    · simpa using r1X v (r1.mem_support_of_mem_edges he hv)
    · simpa using r2X v (r2.mem_support_of_mem_edges he hv)) hrn
  have hA : ∀ v (h : v ∈ Xᶜ), v ∈ ({a} : Set V) →
      some ⟨v, h⟩ ∈ ({some ⟨a, ha⟩} : Set (Option (Xᶜ : Set V))) := by
    intro v hv hva; simp only [Set.mem_singleton_iff] at hva ⊢; subst hva; rfl
  have inX : ∀ v, v ∈ X → v ∉ ({a} : Set V) := by
    intro v hv hva; simp only [Set.mem_singleton_iff] at hva; subst hva; exact ha hv
  refine ⟨r1, r2.append rP, ?_, fun v hv => inX v (r1X v hv), ?_⟩
  · refine nodup_of_trace (X := Xᶜ) (A := P.edges) (B := B) ?_ hP.isTrail.edges_nodup hBn
    rw [Walk.edges_append, List.map_append, List.map_append, eP, ← hB, List.map_append]
    exact perm6 _ _ _
  · intro v hv
    rw [Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv
    · exact inX v (r2X v hv)
    · refine avoid_of_lift (X := Xᶜ) (T := [c]) hA hPA (fun v hv => Or.inl (rPc v hv)) ?_ ?_ v hv
      · intro v hv; rcases rPs v hv with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])
      · intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact inX _ hcX

end C56
end Q36

namespace Q36
open SimpleGraph
section L3step
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

theorem L3_step [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G X)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G X)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _)))) (hK : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _))))
    {a x1 x2 x3 x4 : V} (ha : a ∉ X) (n1 : x1 ≠ a) (n2 : x2 ≠ a) (n3 : x3 ≠ a) (n4 : x4 ≠ a) :
    (∃ (zZP : G.Walk x1 x2) (zZQ : G.Walk x3 x4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({a}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({a}) : Set _)) := by
  by_cases h1 : x1 ∈ X <;> by_cases h2 : x2 ∈ X <;> by_cases h3 : x3 ∈ X <;>
    by_cases h4 : x4 ∈ X
  · exact L3_C3 D hH ha h1 h2 h3 h4
  · exact L3_C6 D hH ha h1 h2 h3 h4 n4
  · exact (Link2.rev2 (L3_C6 D hH ha h1 h2 h4 h3 n3))
  · exact L3_C4 D ha h1 h2 h3 h4 n3 n4
  · exact (Link2.swap (L3_C6 D hH ha h3 h4 h1 h2 n2))
  · exact L3_C5 D hH hK ha h1 h2 h3 h4 n2 n4
  · exact (Link2.rev2 (L3_C5 D hH hK ha h1 h2 h4 h3 n2 n3))
  · exact L3_C2 D hK ha h1 h2 h3 h4 n2 n3 n4
  · exact (Link2.swap (Link2.rev2 (L3_C6 D hH ha h3 h4 h2 h1 n1)))
  · exact (Link2.rev1 (L3_C5 D hH hK ha h2 h1 h3 h4 n1 n4))
  · exact (Link2.rev2 (Link2.rev1 (L3_C5 D hH hK ha h2 h1 h4 h3 n1 n3)))
  · exact (Link2.rev1 (L3_C2 D hK ha h2 h1 h3 h4 n1 n3 n4))
  · exact (Link2.swap (L3_C4 D ha h3 h4 h1 h2 n1 n2))
  · exact (Link2.swap (L3_C2 D hK ha h3 h4 h1 h2 n4 n1 n2))
  · exact (Link2.swap (Link2.rev1 (L3_C2 D hK ha h4 h3 h1 h2 n3 n1 n2)))
  · exact L3_C1 D hK ha h1 h2 h3 h4 n1 n2 n3 n4

theorem L3_of_cut [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G X)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G X)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _)))) (hK : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _))))
    (hK' : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G Xᶜᶜ)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G Xᶜᶜ)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _)))) : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : G.Walk zZ1 zZ2) (zZQ : G.Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _))) := by
  intro a x1 x2 x3 x4 n1 n2 n3 n4
  by_cases ha : a ∈ X
  · exact L3_step (NT3.compl D) hK hK' (by simpa using ha) n1 n2 n3 n4
  · exact L3_step D hH hK ha n1 n2 n3 n4

end L3step
end Q36

namespace Q36
open SimpleGraph
section SuppL
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p q x1 x2 y1 y2 : V}

lemma supp_lift_walk (D : (G.Adj p q ∧ (∀ zZz, G.Adj p zZz ↔ zZz = q ∨ zZz = x1 ∨ zZz = x2) ∧ (∀ zZz, G.Adj q zZz ↔ zZz = p ∨ zZz = y1 ∨ zZz = y2) ∧ x1 ≠ x2 ∧ y1 ≠ y2 ∧ ¬ G.Adj x1 x2 ∧ ¬ G.Adj y1 y2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ y1 ≠ p ∧ y2 ≠ p ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2)) {u v : {x : V // x ≠ p ∧ x ≠ q}}
    (w : ((Classical.choose supp_ex G p q)).Walk u v) :
    ∃ r : G.Walk u v, (∀ x ∈ r.support, (∃ y ∈ w.support, (y : V) = x) ∨ x = p ∨ x = q) ∧
      r.edges = (w.darts.map fun d => (if G.Adj d.fst d.snd then [s((d.fst : V), (d.snd : V))] else if G.Adj d.fst p ∧ G.Adj d.snd p then [s((d.fst : V), p), s(p, (d.snd : V))] else [s((d.fst : V), q), s(q, (d.snd : V))])).flatten := by
  obtain ⟨r, -, h2, h3⟩ := supp_lift_aux (SuppData.pq D) w
  refine ⟨r, fun x hx => ?_, h3⟩
  rcases h2 x hx with h | h
  · left; simpa using h
  · exact Or.inr h

theorem link2_of_supp (D : (G.Adj p q ∧ (∀ zZz, G.Adj p zZz ↔ zZz = q ∨ zZz = x1 ∨ zZz = x2) ∧ (∀ zZz, G.Adj q zZz ↔ zZz = p ∨ zZz = y1 ∨ zZz = y2) ∧ x1 ≠ x2 ∧ y1 ≠ y2 ∧ ¬ G.Adj x1 x2 ∧ ¬ G.Adj y1 y2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ y1 ≠ p ∧ y2 ≠ p ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2)) {A : Set V}
    {s1 t1 s2 t2 : {x : V // x ≠ p ∧ x ≠ q}}
    (hL : (∃ (zZP : (((Classical.choose supp_ex G p q))).Walk s1 t1) (zZQ : (((Classical.choose supp_ex G p q))).Walk s2 t2), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (((Subtype.val ⁻¹' A)) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (((Subtype.val ⁻¹' A)) : Set _))) (hpA : p ∉ A) (hqA : q ∉ A) :
    (∃ (zZP : G.Walk s1 t1) (zZQ : G.Walk s2 t2), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) := by
  obtain ⟨P, Q, hn, hPA, hQA⟩ := hL
  obtain ⟨r1, s1r, e1⟩ := supp_lift_walk D P
  obtain ⟨r2, s2r, e2⟩ := supp_lift_walk D Q
  rw [List.nodup_append] at hn
  have tP : P.IsTrail := ⟨hn.1⟩
  have tQ : Q.IsTrail := ⟨hn.2.1⟩
  have hd : ∀ e ∈ P.edges, e ∉ Q.edges := fun e he he' => hn.2.2 e he e he' rfl
  refine ⟨r1, r2, ?_, ?_, ?_⟩
  · rw [List.nodup_append, e1, e2]
    refine ⟨supp_lift_nodup (SuppData.pq D) (SuppData.twoP D) (SuppData.twoQ D) P tP, supp_lift_nodup (SuppData.pq D) (SuppData.twoP D) (SuppData.twoQ D) Q tQ, ?_⟩
    rintro e he e' he' rfl
    exact supp_lift_disjoint (SuppData.pq D) (SuppData.twoP D) (SuppData.twoQ D) P Q hd he he'
  · intro x hx hxA
    rcases s1r x hx with ⟨y, hy, rfl⟩ | rfl | rfl
    · exact hPA y hy hxA
    · exact hpA hxA
    · exact hqA hxA
  · intro x hx hxA
    rcases s2r x hx with ⟨y, hy, rfl⟩ | rfl | rfl
    · exact hQA y hy hxA
    · exact hpA hxA
    · exact hqA hxA

theorem L3_of_supp (D : (G.Adj p q ∧ (∀ zZz, G.Adj p zZz ↔ zZz = q ∨ zZz = x1 ∨ zZz = x2) ∧ (∀ zZz, G.Adj q zZz ↔ zZz = p ∨ zZz = y1 ∨ zZz = y2) ∧ x1 ≠ x2 ∧ y1 ≠ y2 ∧ ¬ G.Adj x1 x2 ∧ ¬ G.Adj y1 y2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ y1 ≠ p ∧ y2 ≠ p ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2)) (hL : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose supp_ex G p q)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose supp_ex G p q)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _)))) {a z1 z2 z3 z4 : V}
    (ha : a ≠ p ∧ a ≠ q) (h1 : z1 ≠ p ∧ z1 ≠ q) (h2 : z2 ≠ p ∧ z2 ≠ q) (h3 : z3 ≠ p ∧ z3 ≠ q)
    (h4 : z4 ≠ p ∧ z4 ≠ q) (n1 : z1 ≠ a) (n2 : z2 ≠ a) (n3 : z3 ≠ a) (n4 : z4 ≠ a) :
    (∃ (zZP : G.Walk z1 z2) (zZQ : G.Walk z3 z4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({a}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({a}) : Set _)) := by
  have := hL ⟨a, ha⟩ ⟨z1, h1⟩ ⟨z2, h2⟩ ⟨z3, h3⟩ ⟨z4, h4⟩ (fun h => n1 (congrArg Subtype.val h))
    (fun h => n2 (congrArg Subtype.val h)) (fun h => n3 (congrArg Subtype.val h))
    (fun h => n4 (congrArg Subtype.val h))
  refine link2_of_supp D (A := {a}) (s1 := ⟨z1, h1⟩) (t1 := ⟨z2, h2⟩) (s2 := ⟨z3, h3⟩)
    (t2 := ⟨z4, h4⟩) ?_ (fun h => ha.1 (Set.mem_singleton_iff.mp h).symm)
    (fun h => ha.2 (Set.mem_singleton_iff.mp h).symm)
  have e : (Subtype.val ⁻¹' ({a} : Set V) : Set {x : V // x ≠ p ∧ x ≠ q}) = {⟨a, ha⟩} := by
    ext y; simp [Subtype.ext_iff]
  rw [e]; exact this

end SuppL
end Q36

namespace Q36
open SimpleGraph
section Tri
variable {V : Type*} {G : SimpleGraph V}


lemma nbr_two [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) {p q : V} (h : G.Adj p q) :
    ∃ x1 x2, x1 ≠ x2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ ∀ z, G.Adj p z ↔ z = q ∨ z = x1 ∨ z = x2 := by
  have h2 : (G.neighborSet p \ {q}).ncard = 2 := by
    rw [Set.ncard_diff_singleton_of_mem (s := G.neighborSet p) h, hG p]
  obtain ⟨x1, x2, hne, he⟩ := Set.ncard_eq_two.mp h2
  have m1 : x1 ∈ G.neighborSet p \ {q} := he ▸ Set.mem_insert _ _
  have m2 : x2 ∈ G.neighborSet p \ {q} := he ▸ Set.mem_insert_of_mem _ rfl
  refine ⟨x1, x2, hne, m1.2, m2.2, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · by_cases hzq : z = q
    · exact Or.inl hzq
    · have : z ∈ G.neighborSet p \ {q} := ⟨hz, hzq⟩
      rw [he] at this
      exact Or.inr this
  · rintro (rfl | rfl | rfl)
    · exact h
    · exact m1.1
    · exact m2.1

lemma out_le_one [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) {z u v : V} (hu : G.Adj z u) (hv : G.Adj z v)
    (huv : u ≠ v) (Z : Set V) (hZu : u ∈ Z) (hZv : v ∈ Z) :
    (G.neighborSet z ∩ Zᶜ).encard ≤ 1 := by
  have hsp := nbr_split_le hG z (Z := Zᶜ) (W := {u, v}) (by
    rw [Set.disjoint_left]; rintro x hx (rfl | rfl)
    · exact hx hZu
    · exact hx hZv)
  have : G.neighborSet z ∩ {u, v} = {u, v} := by
    rw [Set.inter_eq_right]; rintro x (rfl | rfl)
    · exact hu
    · exact hv
  rw [this, Set.encard_pair huv] at hsp
  have hf : (G.neighborSet z ∩ Zᶜ).encard ≠ ⊤ := Set.encard_ne_top_iff.mpr (Set.toFinite _)
  generalize (G.neighborSet z ∩ Zᶜ).encard = t at *
  lift t to ℕ using hf
  norm_cast at *
  omega

lemma triangle_cut [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w)
    (huw : G.Adj u w) : ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (({u, v, w}) : Set _) ∧ zZy ∉ (({u, v, w}) : Set _)}).encard ≤ 3 := by
  let Z : Set V := {u, v, w}
  have sub : {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ⊆ (fun y => s(u, y)) '' (G.neighborSet u ∩ Zᶜ) ∪
      (fun y => s(v, y)) '' (G.neighborSet v ∩ Zᶜ) ∪ (fun y => s(w, y)) '' (G.neighborSet w ∩ Zᶜ) := by
    rintro e ⟨he, x, y, rfl, hx, hy⟩
    rcases hx with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨y, ⟨he, hy⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨y, ⟨he, hy⟩, rfl⟩)
    · exact Or.inr ⟨y, ⟨he, hy⟩, rfl⟩
  have b1 := out_le_one hG huv huw hvw.ne Z (by simp [Z]) (by simp [Z])
  have b2 := out_le_one hG huv.symm hvw huw.ne Z (by simp [Z]) (by simp [Z])
  have b3 := out_le_one hG huw.symm hvw.symm huv.ne Z (by simp [Z]) (by simp [Z])
  calc ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard ≤ _ := Set.encard_le_encard sub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ _ := add_le_add (Set.encard_union_le _ _) le_rfl
    _ ≤ 1 + 1 + 1 := add_le_add (add_le_add ((Set.encard_image_le _ _).trans b1)
        ((Set.encard_image_le _ _).trans b2)) ((Set.encard_image_le _ _).trans b3)
    _ = 3 := by norm_num

lemma two_outside [Fintype V] [DecidableEq V] (h : 5 ≤ Fintype.card V) (u v w : V) :
    ∃ c d, c ∉ ({u, v, w} : Set V) ∧ d ∉ ({u, v, w} : Set V) ∧ c ≠ d := by
  have hc : 1 < (Finset.univ \ {u, v, w} : Finset V).card := by
    rw [Finset.card_univ_diff]
    have : ({u, v, w} : Finset V).card ≤ 3 := Finset.card_le_three
    omega
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp hc
  refine ⟨c, d, ?_, ?_, hcd⟩
  · simpa using hc
  · simpa using hd

lemma noTri [Fintype V] [DecidableEq V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) (hN : (∀ zZZ, ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (zZZ : Set _) ∧ zZy ∉ (zZZ : Set _)}).encard ≤ 3 → ∀ zZa zZb zZc zZd, zZa ∈ zZZ → zZb ∈ zZZ → zZa ≠ zZb → zZc ∉ zZZ → zZd ∉ zZZ → zZc ≠ zZd → False))
    (h5 : 5 ≤ Fintype.card V) {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) :
    False := by
  obtain ⟨c, d, hc, hd, hcd⟩ := two_outside h5 u v w
  exact hN {u, v, w} (triangle_cut hG huv hvw huw) u v c d (by simp) (by simp) huv.ne hc hd hcd

theorem suppData_of [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3))
    (hc : G.IsEdgeConnected 3) (hN : (∀ zZZ, ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (zZZ : Set _) ∧ zZy ∉ (zZZ : Set _)}).encard ≤ 3 → ∀ zZa zZb zZc zZd, zZa ∈ zZZ → zZb ∈ zZZ → zZa ≠ zZb → zZc ∉ zZZ → zZd ∉ zZZ → zZc ≠ zZd → False)) (h5 : 5 ≤ Fintype.card V) {p q : V}
    (h : G.Adj p q) : ∃ x1 x2 y1 y2, (G.Adj p q ∧ (∀ zZz, G.Adj p zZz ↔ zZz = q ∨ zZz = x1 ∨ zZz = x2) ∧ (∀ zZz, G.Adj q zZz ↔ zZz = p ∨ zZz = y1 ∨ zZz = y2) ∧ x1 ≠ x2 ∧ y1 ≠ y2 ∧ ¬ G.Adj x1 x2 ∧ ¬ G.Adj y1 y2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ y1 ≠ p ∧ y2 ≠ p ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2) ∧
      ∀ Z : Set V, p ∈ Z → x1 ∈ Z → x2 ∈ Z → q ∉ Z → y1 ∉ Z → y2 ∉ Z →
        4 ≤ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard := by
  obtain ⟨x1, x2, hx, x1q, x2q, pN⟩ := nbr_two hG h
  obtain ⟨y1, y2, hy, y1p, y2p, qN⟩ := nbr_two hG h.symm
  have px1 : G.Adj p x1 := (pN x1).2 (Or.inr (Or.inl rfl))
  have px2 : G.Adj p x2 := (pN x2).2 (Or.inr (Or.inr rfl))
  have qy1 : G.Adj q y1 := (qN y1).2 (Or.inr (Or.inl rfl))
  have qy2 : G.Adj q y2 := (qN y2).2 (Or.inr (Or.inr rfl))
  have tri : ∀ z, G.Adj p z → G.Adj q z → False := fun z hp hq => noTri hG hN h5 h hq.symm.symm hp
  refine ⟨x1, x2, y1, y2, ⟨h, pN, qN, hx, hy, fun h' => noTri hG hN h5 px1 h' px2,
    fun h' => noTri hG hN h5 qy1 h' qy2, x1q, x2q, y1p, y2p, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro rfl; exact tri _ px1 qy1
  · rintro rfl; exact tri _ px1 qy2
  · rintro rfl; exact tri _ px2 qy1
  · rintro rfl; exact tri _ px2 qy2
  · intro Z hp h1 _ hq h2 _
    by_contra hlt
    push Not at hlt
    have h3 : ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard ≤ 3 := by
      have hf : ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard ≠ ⊤ := ne_top_of_lt hlt
      generalize ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard = t at *
      lift t to ℕ using hf
      norm_cast at *
      omega
    have hpx : p ≠ x1 := px1.ne
    have hqy : q ≠ y1 := qy1.ne
    exact hN Z h3 p x1 q y1 hp h1 hpx hq h2 hqy

end Tri
end Q36

namespace Q36
open SimpleGraph
section L3ind


lemma card_option_lt {V : Type} [Fintype V] (Z : Set V) [Fintype Z] {c d : V} (hc : c ∉ Z)
    (hd : d ∉ Z) (hcd : c ≠ d) : Fintype.card (Option Z) < Fintype.card V := by
  classical
  rw [Fintype.card_option]
  have h1 : Fintype.card Z = (Finset.univ.filter (· ∈ Z)).card := by
    rw [Fintype.card_subtype]
  have h2 : (Finset.univ.filter (· ∈ Z)) ⊆ Finset.univ \ {c, d} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and]
    rintro (rfl | rfl)
    · exact hc hx
    · exact hd hx
  have h3 := Finset.card_le_card h2
  rw [Finset.card_univ_diff, Finset.card_pair hcd] at h3
  have h4 : 2 ≤ Fintype.card V := by
    have := Finset.card_le_univ ({c, d} : Finset V)
    rw [Finset.card_pair hcd] at this; exact this
  omega

theorem L3_all (hbase : (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ zZv, (G.neighborSet zZv).ncard = 3) → G.IsEdgeConnected 3 → (∀ zZZ, ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (zZZ : Set _) ∧ zZy ∉ (zZZ : Set _)}).encard ≤ 3 → ∀ zZa zZb zZc zZd, zZa ∈ zZZ → zZb ∈ zZZ → zZa ≠ zZb → zZc ∉ zZZ → zZd ∉ zZZ → zZc ≠ zZd → False) → ∀ a x1 x2 x3 x4 : V, x1 ≠ a → x2 ≠ a → x3 ≠ a → x4 ≠ a → (Fintype.card V < 5 ∨ ∀ p q, G.Adj p q → (p = a ∨ p = x1 ∨ p = x2 ∨ p = x3 ∨ p = x4) ∨ (q = a ∨ q = x1 ∨ q = x2 ∨ q = x3 ∨ q = x4)) → (∃ (zZP : G.Walk x1 x2) (zZQ : G.Walk x3 x4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({a}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({a}) : Set _)))) : ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n → (∀ zZv, (G.neighborSet zZv).ncard = 3) →
    G.IsEdgeConnected 3 → (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : G.Walk zZ1 zZ2) (zZQ : G.Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G _ hn hG hc
  subst hn
  have IH : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < Fintype.card V → (∀ zZv, (H.neighborSet zZv).ncard = 3) →
      H.IsEdgeConnected 3 → (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : H.Walk zZ1 zZ2) (zZQ : H.Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _))) := by
    intro W _ H hW hH hHc
    classical
    exact ih _ hW W H rfl hH hHc
  by_cases hN : (∀ zZZ, ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (zZZ : Set _) ∧ zZy ∉ (zZZ : Set _)}).encard ≤ 3 → ∀ zZa zZb zZc zZd, zZa ∈ zZZ → zZb ∈ zZZ → zZa ≠ zZb → zZc ∉ zZZ → zZd ∉ zZZ → zZc ≠ zZd → False)
  · intro a x1 x2 x3 x4 n1 n2 n3 n4
    let T : V → Prop := fun p => p = a ∨ p = x1 ∨ p = x2 ∨ p = x3 ∨ p = x4
    by_cases hb : Fintype.card V < 5 ∨ ∀ p q, G.Adj p q → T p ∨ T q
    · exact hbase V G hG hc hN a x1 x2 x3 x4 n1 n2 n3 n4 hb
    · push Not at hb
      obtain ⟨h5, p, q, hpq, hp, hq⟩ := hb
      obtain ⟨y1, y2, z1, z2, D, hnt⟩ := suppData_of hG hc hN h5 hpq
      have hS : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose supp_ex G p q)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose supp_ex G p q)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _))) := IH _ ((Classical.choose supp_ex G p q))
        (Fintype.card_subtype_lt (p := fun v => v ≠ p ∧ v ≠ q) (x := p) (by simp))
        (supp_cubic D hG) (supp_isEdgeConnected D hc hnt)
      simp only [T, not_or] at hp hq
      exact L3_of_supp D hS ⟨fun h => hp.1 h.symm, fun h => hq.1 h.symm⟩
        ⟨fun h => hp.2.1 h.symm, fun h => hq.2.1 h.symm⟩
        ⟨fun h => hp.2.2.1 h.symm, fun h => hq.2.2.1 h.symm⟩
        ⟨fun h => hp.2.2.2.1 h.symm, fun h => hq.2.2.2.1 h.symm⟩
        ⟨fun h => hp.2.2.2.2 h.symm, fun h => hq.2.2.2.2 h.symm⟩ n1 n2 n3 n4
  · skip
    push Not at hN
    obtain ⟨Z, h3, a, b, c, d, ha, hb, hab, hc', hd, hcd, -⟩ := hN
    classical
    have D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ Z ∧ zZb ∈ Z ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ Z ∧ zZd ∉ Z ∧ zZc ≠ zZd) := ⟨hG, hc, h3, ⟨a, b, ha, hb, hab⟩, ⟨c, d, hc', hd, hcd⟩⟩
    obtain ⟨hHc, hHe, hKc, hKe⟩ := (NT3.props D)
    obtain ⟨-, -, hKc', hKe'⟩ := (NT3.props (NT3.compl D))
    refine L3_of_cut D (IH _ _ (card_option_lt Z hc' hd hcd) hHc hHe)
      (IH _ _ (card_option_lt Zᶜ (c := a) (d := b) (by simpa using ha) (by simpa using hb) hab)
        hKc hKe) ?_
    refine IH _ _ ?_ hKc' hKe'
    exact card_option_lt Zᶜᶜ (by simpa using hc') (by simpa using hd) hcd

end L3ind
end Q36

namespace Q36
open SimpleGraph
section ReachVE
variable {V : Type*} {G : SimpleGraph V}

theorem reach_avoid_ve [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) (hc : G.IsEdgeConnected 3) {a x y : V}
    (e : Sym2 V) (hx : x ≠ a) (hy : y ≠ a) :
    ∃ r : G.Walk x y, a ∉ r.support ∧ e ∉ r.edges := by
  by_contra hno
  push Not at hno
  let Z : Set V := {w | ∃ r : G.Walk x w, a ∉ r.support ∧ e ∉ r.edges}
  have hxZ : x ∈ Z := ⟨.nil, by simpa using hx.symm, by simp⟩
  have hyZ : y ∉ Z := fun ⟨r, h1, h2⟩ => h2 (hno r h1)
  have haZ : a ∉ Z := fun ⟨r, h1, _⟩ => h1 r.end_mem_support
  have ext : ∀ z ∈ Z, ∀ w, G.Adj z w → w ≠ a → s(z, w) ≠ e → w ∈ Z := by
    rintro z ⟨r, h1, h2⟩ w hzw hw he
    refine ⟨r.concat hzw, ?_, ?_⟩
    · rw [Walk.support_concat, List.mem_append, List.mem_singleton, not_or]
      exact ⟨h1, fun h => hw h.symm⟩
    · rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton,
        not_or]
      exact ⟨h2, fun h => he h.symm⟩
  let W : Set V := (Z ∪ {a})ᶜ
  have hyW : y ∈ W := by simp [W, hyZ, hy]
  have hxW : x ∉ W := by simp [W, hxZ]
  have subZ : {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ⊆ (fun z => s(z, a)) '' (G.neighborSet a ∩ Z) ∪ {e} := by
    rintro f ⟨hf, u, v, rfl, hu, hv⟩
    by_cases hva : v = a
    · subst hva; exact Or.inl ⟨u, ⟨(show G.Adj u v from hf).symm, hu⟩, rfl⟩
    · by_cases he : s(u, v) = e
      · exact Or.inr he
      · exact absurd (ext u hu v hf hva he) hv
  have subW : {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (W : Set _) ∧ zZy ∉ (W : Set _)} ⊆ (fun z => s(z, a)) '' (G.neighborSet a ∩ W) ∪ {e} := by
    rintro f ⟨hf, u, v, rfl, hu, hv⟩
    by_cases hva : v = a
    · subst hva; exact Or.inl ⟨u, ⟨(show G.Adj u v from hf).symm, hu⟩, rfl⟩
    · by_cases he : s(u, v) = e
      · exact Or.inr he
      · exfalso
        have hvZ : v ∈ Z := by
          by_contra hvZ
          exact hv (by simp [W, hvZ, hva])
        have hua : u ≠ a := fun h => hu (Or.inr h)
        exact hu (Or.inl (ext v hvZ u (show G.Adj u v from hf).symm hua
          (by rw [Sym2.eq_swap]; exact he)))
  rw [isEdgeConnected_iff_cut] at hc
  have h1 := (hc Z ⟨x, hxZ⟩ ⟨y, hyZ⟩).trans ((Set.encard_le_encard subZ).trans
    ((Set.encard_union_le _ _).trans (add_le_add (Set.encard_image_le _ _) le_rfl)))
  have h2 := (hc W ⟨y, hyW⟩ ⟨x, hxW⟩).trans ((Set.encard_le_encard subW).trans
    ((Set.encard_union_le _ _).trans (add_le_add (Set.encard_image_le _ _) le_rfl)))
  have h3 := nbr_split_le hG a (Z := Z) (W := W) (by
    rw [Set.disjoint_left]; intro v hv hw; exact hw (Or.inl hv))
  rw [Set.encard_singleton] at h1 h2
  have hfin1 : (G.neighborSet a ∩ Z).encard ≠ ⊤ := Set.encard_ne_top_iff.mpr (Set.toFinite _)
  have hfin2 : (G.neighborSet a ∩ W).encard ≠ ⊤ := Set.encard_ne_top_iff.mpr (Set.toFinite _)
  generalize (G.neighborSet a ∩ Z).encard = A at h1 h3 hfin1
  generalize (G.neighborSet a ∩ W).encard = B at h2 h3 hfin2
  lift A to ℕ using hfin1
  lift B to ℕ using hfin2
  norm_cast at h1 h2 h3
  omega

end ReachVE
end Q36

namespace Q36
open SimpleGraph
section BaseE
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

lemma link2_easy [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) (hc : G.IsEdgeConnected 3) {a x1 x2 x3 x4 : V}
    (n1 : x1 ≠ a) (n2 : x2 ≠ a) (n3 : x3 ≠ a) (n4 : x4 ≠ a)
    (h : x1 = x2 ∨ G.Adj x1 x2 ∨ (x1 ≠ x2 ∧ ∃ y, G.Adj x1 y ∧ G.Adj y x2 ∧ y ≠ a ∧ y ≠ x3 ∧ y ≠ x4)) :
    (∃ (zZP : G.Walk x1 x2) (zZQ : G.Walk x3 x4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({a}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({a}) : Set _)) := by
  have avoidQ : ∀ (Q : G.Walk x3 x4), a ∉ Q.support → ∀ v ∈ Q.bypass.support, v ∉ ({a} : Set V) :=
    fun Q hQ v hv hva => hQ ((Set.mem_singleton_iff.mp hva) ▸ Q.support_bypass_subset hv)
  rcases h with rfl | hadj | ⟨h12, y, h1, h2, hya, hy3, hy4⟩
  · obtain ⟨Q, hQ⟩ := reach_avoid_one hG hc n3 n4
    refine ⟨.nil, Q.bypass, by simpa using Q.bypass_isPath.isTrail.edges_nodup, ?_, avoidQ Q hQ⟩
    simpa using n1
  · obtain ⟨Q, hQa, hQe⟩ := reach_avoid_ve hG hc s(x1, x2) n3 n4
    refine ⟨.cons hadj .nil, Q.bypass, ?_, ?_, avoidQ Q hQa⟩
    · simp only [Walk.edges_cons, Walk.edges_nil, List.singleton_append, List.nodup_cons]
      exact ⟨fun h => hQe (Q.edges_bypass_subset h), Q.bypass_isPath.isTrail.edges_nodup⟩
    · intro v hv hva
      simp only [Set.mem_singleton_iff] at hva; subst hva
      simp at hv; rcases hv with rfl | rfl
      · exact n1 rfl
      · exact n2 rfl
  · obtain ⟨Q, hQa, hQy⟩ := reach_avoid_two hG hc (p := a) (q := y) hya.symm n3 hy3.symm n4
      hy4.symm
    refine ⟨.cons h1 (.cons h2 .nil), Q.bypass, ?_, ?_, avoidQ Q hQa⟩
    · rw [List.nodup_append]
      refine ⟨?_, Q.bypass_isPath.isTrail.edges_nodup, ?_⟩
      · simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, List.nodup_nil, and_true, not_false_eq_true]
        intro he
        rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨h', _⟩
        · exact G.loopless.irrefl _ h1
        · exact h12 h'
      · intro e he e' he' hee
        subst hee
        have hy : y ∈ e := by
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
            or_false] at he
          rcases he with rfl | rfl <;> simp
        exact hQy (Q.support_bypass_subset (Q.bypass.mem_support_of_mem_edges he' hy))
    · intro v hv hva
      simp only [Set.mem_singleton_iff] at hva; subst hva
      simp at hv; rcases hv with rfl | rfl | rfl
      · exact n1 rfl
      · exact hya rfl
      · exact n2 rfl

end BaseE
end Q36

namespace Q36
open SimpleGraph
section BaseC
variable {V : Type*} {G : SimpleGraph V}

lemma nbr_three [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) (v : V) :
    ∃ u1 u2 u3, u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧ ∀ z, G.Adj v z ↔ z = u1 ∨ z = u2 ∨ z = u3 := by
  obtain ⟨u1, u2, u3, h12, h13, h23, he⟩ := Set.ncard_eq_three.mp (hG v)
  refine ⟨u1, u2, u3, h12, h13, h23, fun z => ?_⟩
  rw [← mem_neighborSet, he]; simp

lemma out_nbrs [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) {a x1 x2 x3 x4 n : V}
    (hT : ∀ z, G.Adj n z → z = a ∨ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4)
    (hP : ¬ (G.Adj n x1 ∧ G.Adj n x2)) (hQ : ¬ (G.Adj n x3 ∧ G.Adj n x4)) :
    G.Adj n a ∧ ∃ p q, (p = x1 ∨ p = x2) ∧ (q = x3 ∨ q = x4) ∧
      ∀ z, G.Adj n z ↔ z = a ∨ z = p ∨ z = q := by
  classical
  let N := G.neighborSet n
  have hfin : N.Finite := Set.toFinite _
  have le1 : ∀ {u v : V}, ¬ (G.Adj n u ∧ G.Adj n v) → (N ∩ {u, v}).ncard ≤ 1 := by
    intro u v h
    rw [Set.ncard_le_one_iff (hfin.subset Set.inter_subset_left)]
    rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
    rcases hy' with rfl | rfl <;> rcases hz' with rfl | rfl
    · rfl
    · exact absurd ⟨hy, hz⟩ h
    · exact absurd ⟨hz, hy⟩ h
    · rfl
  have la : (N ∩ {a}).ncard ≤ 1 :=
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans (by simp)
  have lP := le1 hP
  have lQ := le1 hQ
  have sub : N ⊆ (N ∩ {a}) ∪ (N ∩ {x1, x2}) ∪ (N ∩ {x3, x4}) := by
    intro z hz
    rcases hT z hz with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨hz, rfl⟩)
    · exact Or.inl (Or.inr ⟨hz, Or.inl rfl⟩)
    · exact Or.inl (Or.inr ⟨hz, Or.inr rfl⟩)
    · exact Or.inr ⟨hz, Or.inl rfl⟩
    · exact Or.inr ⟨hz, Or.inr rfl⟩
  have h3 : N.ncard = 3 := hG n
  have hle := (Set.ncard_le_ncard sub (Set.toFinite _)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
  have ea : (N ∩ {a}).ncard = 1 := by omega
  have eP : (N ∩ {x1, x2}).ncard = 1 := by omega
  have eQ : (N ∩ {x3, x4}).ncard = 1 := by omega
  obtain ⟨a', ha'⟩ := Set.ncard_eq_one.mp ea
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp eP
  obtain ⟨q, hq⟩ := Set.ncard_eq_one.mp eQ
  have mp : p ∈ N ∩ {x1, x2} := hp ▸ rfl
  have mq : q ∈ N ∩ {x3, x4} := hq ▸ rfl
  have ma : a' ∈ N ∩ {a} := ha' ▸ rfl
  have haa : a' = a := ma.2
  subst haa
  refine ⟨ma.1, p, q, mp.2, mq.2, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · rcases (sub hz) with (h | h) | h
    · exact Or.inl h.2
    · rw [hp] at h; exact Or.inr (Or.inl h)
    · rw [hq] at h; exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | rfl)
    · exact ma.1
    · exact mp.1
    · exact mq.1

lemma k23_cut [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) {n m a p q : V} (hnm : n ≠ m)
    (hn : ∀ z, G.Adj n z ↔ z = a ∨ z = p ∨ z = q) (hm : ∀ z, G.Adj m z ↔ z = a ∨ z = p ∨ z = q) :
    ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (({a, p, q, n, m}) : Set _) ∧ zZy ∉ (({a, p, q, n, m}) : Set _)}).encard ≤ 3 := by
  let Z : Set V := {a, p, q, n, m}
  have sub : {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ⊆ (fun y => s(a, y)) '' (G.neighborSet a ∩ Zᶜ) ∪
      (fun y => s(p, y)) '' (G.neighborSet p ∩ Zᶜ) ∪ (fun y => s(q, y)) '' (G.neighborSet q ∩ Zᶜ) := by
    rintro e ⟨he, x, y, rfl, hx, hy⟩
    have hxy : G.Adj x y := he
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨y, ⟨he, hy⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨y, ⟨he, hy⟩, rfl⟩)
    · exact Or.inr ⟨y, ⟨he, hy⟩, rfl⟩
    · exfalso; apply hy; rcases (hn y).1 hxy with rfl | rfl | rfl <;> simp [Z]
    · exfalso; apply hy; rcases (hm y).1 hxy with rfl | rfl | rfl <;> simp [Z]
  have an := (hn a).2 (Or.inl rfl); have am := (hm a).2 (Or.inl rfl)
  have pn := (hn p).2 (Or.inr (Or.inl rfl)); have pm := (hm p).2 (Or.inr (Or.inl rfl))
  have qn := (hn q).2 (Or.inr (Or.inr rfl)); have qm := (hm q).2 (Or.inr (Or.inr rfl))
  have b1 := out_le_one hG an.symm am.symm hnm Z (by simp [Z]) (by simp [Z])
  have b2 := out_le_one hG pn.symm pm.symm hnm Z (by simp [Z]) (by simp [Z])
  have b3 := out_le_one hG qn.symm qm.symm hnm Z (by simp [Z]) (by simp [Z])
  calc ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard ≤ _ := Set.encard_le_encard sub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ _ := add_le_add (Set.encard_union_le _ _) le_rfl
    _ ≤ 1 + 1 + 1 := add_le_add (add_le_add ((Set.encard_image_le _ _).trans b1)
        ((Set.encard_image_le _ _).trans b2)) ((Set.encard_image_le _ _).trans b3)
    _ = 3 := by norm_num

lemma all_adj_small [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3))
    (h5 : Fintype.card V < 5) {u v : V} (huv : u ≠ v) : G.Adj u v := by
  have hd : (G.neighborFinset u).card = 3 := by
    rw [← hG u, ← Set.ncard_coe_finset, coe_neighborFinset]
  have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
    intro x hx; simp only [mem_neighborFinset] at hx
    exact Finset.mem_erase.mpr ⟨hx.ne', Finset.mem_univ _⟩
  have hc : (Finset.univ.erase u).card ≤ 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  have := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hv : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
  rw [← this, mem_neighborFinset] at hv
  exact hv

end BaseC
end Q36

namespace Q36
open SimpleGraph
section BaseD
variable {V : Type*} {G : SimpleGraph V}

lemma adj_of_three [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) {v u1 u2 u3 : V}
    (h : ∀ z, G.Adj v z → z = u1 ∨ z = u2 ∨ z = u3) : G.Adj v u1 := by
  obtain ⟨w1, w2, w3, d12, d13, d23, he⟩ := nbr_three hG v
  by_contra hn
  have c : ∀ w, G.Adj v w → w = u2 ∨ w = u3 := by
    intro w hw
    rcases h w hw with rfl | h' | h'
    · exact absurd hw hn
    · exact Or.inl h'
    · exact Or.inr h'
  have m1 := c w1 ((he w1).2 (Or.inl rfl))
  have m2 := c w2 ((he w2).2 (Or.inr (Or.inl rfl)))
  have m3 := c w3 ((he w3).2 (Or.inr (Or.inr rfl)))
  rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl <;> rcases m3 with h3 | h3 <;>
    simp_all

lemma five_le_card [Fintype V] [DecidableEq V] {a b c d e : V} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e) : 5 ≤ Fintype.card V := by
  have : ({a, b, c, d, e} : Finset V).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]), Finset.card_pair hde]
  rw [← this]; exact Finset.card_le_univ _


theorem disj_core [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3))
    (hN : (∀ zZZ, ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (zZZ : Set _) ∧ zZy ∉ (zZZ : Set _)}).encard ≤ 3 → ∀ zZa zZb zZc zZd, zZa ∈ zZZ → zZb ∈ zZZ → zZa ≠ zZb → zZc ∉ zZZ → zZd ∉ zZZ → zZc ≠ zZd → False)) {a p p' q q' : V} (hap : a ≠ p) (hap' : a ≠ p') (haq : a ≠ q) (haq' : a ≠ q')
    (hpp' : p ≠ p') (hpq : p ≠ q) (hpq' : p ≠ q') (hp'q : p' ≠ q) (hp'q' : p' ≠ q')
    (hqq' : q ≠ q')
    (hT : ∀ u v, G.Adj u v → (u = a ∨ u = p ∨ u = p' ∨ u = q ∨ u = q') ∨ (v = a ∨ v = p ∨ v = p' ∨ v = q ∨ v = q'))
    (e1 : ¬ G.Adj p p') (e2 : ¬ G.Adj q q')
    (cP : ∀ y, G.Adj y p → G.Adj y p' → (y = a ∨ y = p ∨ y = p' ∨ y = q ∨ y = q'))
    (cQ : ∀ y, G.Adj y q → G.Adj y q' → (y = a ∨ y = p ∨ y = p' ∨ y = q ∨ y = q'))
    {n : V} (hn : ¬ (n = a ∨ n = p ∨ n = p' ∨ n = q ∨ n = q')) (hnb : ∀ z, G.Adj n z ↔ z = a ∨ z = p ∨ z = q) :
    False := by
  have h5 := five_le_card hap hap' haq haq' hpp' hpq hpq' hp'q hp'q' hqq'
  have tri := fun {u v w : V} => @noTri V G _ _ hG hN h5 u v w
  have na := (hnb a).2 (Or.inl rfl)
  have np := (hnb p).2 (Or.inr (Or.inl rfl))
  have nq := (hnb q).2 (Or.inr (Or.inr rfl))
  have pq : ¬ G.Adj p q := fun h => tri np h nq
  have pa : ¬ G.Adj p a := fun h => tri np h na
  have outT : ∀ z, ¬ (z = a ∨ z = p ∨ z = p' ∨ z = q ∨ z = q') → ∀ y, G.Adj z y → (y = a ∨ y = p ∨ y = p' ∨ y = q ∨ y = q') := by
    intro z hz y hy
    rcases hT z y hy with h | h
    · exact absurd h hz
    · exact h
  have zclass : ∀ z, G.Adj p z → z = q' ∨ (¬ (z = a ∨ z = p ∨ z = p' ∨ z = q ∨ z = q') ∧ ∃ s, (s = q ∨ s = q') ∧
      ∀ y, G.Adj z y ↔ y = a ∨ y = p ∨ y = s) := by
    intro z hz
    by_cases hzT : (z = a ∨ z = p ∨ z = p' ∨ z = q ∨ z = q')
    · rcases hzT with rfl | rfl | rfl | rfl | rfl
      · exact absurd hz pa
      · exact absurd hz (G.loopless.irrefl _)
      · exact absurd hz e1
      · exact absurd hz pq
      · exact Or.inl rfl
    · right
      obtain ⟨-, r, s, hr, hs, hiff⟩ := out_nbrs hG (n := z) (fun y hy => outT z hzT y hy)
        (fun h => hzT (cP z h.1 h.2)) (fun h => hzT (cQ z h.1 h.2))
      have hpz := (hiff p).1 hz.symm
      refine ⟨hzT, s, hs, ?_⟩
      rcases hpz with h | rfl | rfl
      · exact absurd h.symm hap
      · exact hiff
      · rcases hs with h | h
        · exact absurd h hpq
        · exact absurd h hpq'
  have K23fin : ∀ z1 z2, z1 ≠ z2 → ¬ (z1 = a ∨ z1 = p ∨ z1 = p' ∨ z1 = q ∨ z1 = q') → ¬ (z2 = a ∨ z2 = p ∨ z2 = p' ∨ z2 = q ∨ z2 = q') → ∀ s,
      (s = q ∨ s = q') → (∀ y, G.Adj z1 y ↔ y = a ∨ y = p ∨ y = s) →
      (∀ y, G.Adj z2 y ↔ y = a ∨ y = p ∨ y = s) → False := by
    intro z1 z2 hne t1 t2 s hs i1 i2
    have nz : ∀ w, (w = a ∨ w = p ∨ w = p' ∨ w = q ∨ w = q') → w ≠ z1 ∧ w ≠ z2 := fun w hw =>
      ⟨fun h => t1 (h ▸ hw), fun h => t2 (h ▸ hw)⟩
    have tp' : (p' = a ∨ p' = p ∨ p' = p' ∨ p' = q ∨ p' = q') := Or.inr (Or.inr (Or.inl rfl))
    rcases hs with hs | hs <;> subst s <;> have hcut := k23_cut hG hne i1 i2
    · have tq' : (q' = a ∨ q' = p ∨ q' = p' ∨ q' = q ∨ q' = q') := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      refine hN _ hcut a p p' q' (by simp) (by simp) hap ?_ ?_ hp'q'
      · simp [hap'.symm, hpp'.symm, hp'q, (nz _ tp').1, (nz _ tp').2]
      · simp [haq'.symm, hpq'.symm, hqq'.symm, (nz _ tq').1, (nz _ tq').2]
    · have tq : (q = a ∨ q = p ∨ q = p' ∨ q = q ∨ q = q') := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      refine hN _ hcut a p p' q (by simp) (by simp) hap ?_ ?_ hp'q
      · simp [hap'.symm, hpp'.symm, hp'q', (nz _ tp').1, (nz _ tp').2]
      · simp [haq.symm, hpq.symm, hqq', (nz _ tq).1, (nz _ tq).2]
  have triFin : ∀ z, (∀ y, G.Adj z y ↔ y = a ∨ y = p ∨ y = q') → G.Adj p q' → False :=
    fun z i h => tri ((i p).2 (Or.inr (Or.inl rfl))) h ((i q').2 (Or.inr (Or.inr rfl)))
  obtain ⟨w1, w2, w3, d12, d13, d23, he⟩ := nbr_three hG p
  have hw1 := (he w1).2 (Or.inl rfl)
  have hw2 := (he w2).2 (Or.inr (Or.inl rfl))
  have hw3 := (he w3).2 (Or.inr (Or.inr rfl))
  rcases zclass w1 hw1 with rfl | ⟨t1, s1, hs1, i1⟩ <;>
  rcases zclass w2 hw2 with rfl | ⟨t2, s2, hs2, i2⟩ <;>
  rcases zclass w3 hw3 with rfl | ⟨t3, s3, hs3, i3⟩
  · exact d12 rfl
  · exact d12 rfl
  · exact d13 rfl
  · rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl
    · exact K23fin _ _ d23 t2 t3 _ (Or.inl rfl) i2 i3
    · exact triFin _ i3 hw1
    · exact triFin _ i2 hw1
    · exact triFin _ i2 hw1
  · exact d23 rfl
  · rcases hs1 with rfl | rfl <;> rcases hs3 with rfl | rfl
    · exact K23fin _ _ d13 t1 t3 _ (Or.inl rfl) i1 i3
    · exact triFin _ i3 hw2
    · exact triFin _ i1 hw2
    · exact triFin _ i1 hw2
  · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
    · exact K23fin _ _ d12 t1 t2 _ (Or.inl rfl) i1 i2
    · exact triFin _ i2 hw3
    · exact triFin _ i1 hw3
    · exact triFin _ i1 hw3
  · rcases hs1 with rfl | rfl <;> rcases hs2 with h2 | h2 <;> rcases hs3 with h3 | h3
    · subst h2; exact K23fin _ _ d12 t1 t2 _ (Or.inl rfl) i1 i2
    · subst h2; exact K23fin _ _ d12 t1 t2 _ (Or.inl rfl) i1 i2
    · subst h3; exact K23fin _ _ d13 t1 t3 _ (Or.inl rfl) i1 i3
    · subst h2 h3; exact K23fin _ _ d23 t2 t3 _ (Or.inr rfl) i2 i3
    · subst h2 h3; exact K23fin _ _ d23 t2 t3 _ (Or.inl rfl) i2 i3
    · subst h3; exact K23fin _ _ d13 t1 t3 _ (Or.inr rfl) i1 i3
    · subst h2; exact K23fin _ _ d12 t1 t2 _ (Or.inr rfl) i1 i2
    · subst h2; exact K23fin _ _ d12 t1 t2 _ (Or.inr rfl) i1 i2

end BaseD
end Q36

namespace Q36
open SimpleGraph
section BaseF
variable {V : Type*} {G : SimpleGraph V}

lemma pigeon23 {α : Type*} {a c x y z : α} (hx : x = a ∨ x = c) (hy : y = a ∨ y = c)
    (hz : z = a ∨ z = c) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp_all

theorem overlap_core [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) {a c u w : V} (hca : c ≠ a) (hcu : c ≠ u)
    (hcw : c ≠ w)
    (e1 : ¬ G.Adj c u) (e2 : ¬ G.Adj c w)
    (cP : ∀ y, G.Adj y c → G.Adj y u → y = a ∨ y = c ∨ y = w)
    (cQ : ∀ y, G.Adj y c → G.Adj y w → y = a ∨ y = c ∨ y = u)
    (hT : ∀ y z, G.Adj y z → (y = a ∨ y = c ∨ y = u ∨ y = w) ∨ (z = a ∨ z = c ∨ z = u ∨ z = w)) :
    False := by
  have key : ∀ z, G.Adj c z → z = a := by
    intro z hz
    by_cases hzT : z = a ∨ z = c ∨ z = u ∨ z = w
    · rcases hzT with h | rfl | rfl | rfl
      · exact h
      · exact absurd hz (G.loopless.irrefl _)
      · exact absurd hz e1
      · exact absurd hz e2
    · exfalso
      have hout : ∀ y, G.Adj z y → y = a ∨ y = c ∨ y = u ∨ y = c ∨ y = w := by
        intro y hy
        rcases hT z y hy with h | h
        · exact absurd h hzT
        · rcases h with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      obtain ⟨-, p, q, hp, hq, hiff⟩ := out_nbrs hG (n := z) hout
        (fun h => hzT (by rcases cP z h.1 h.2 with h' | h' | h' <;> simp [h']))
        (fun h => hzT (by rcases cQ z h.1 h.2 with h' | h' | h' <;> simp [h']))
      have hzc := (hiff c).1 hz.symm
      have inT3 : ∀ {y}, (y = a ∨ y = c ∨ y = w) → (y = a ∨ y = c ∨ y = u ∨ y = w) := by
        intro y h; rcases h with h | h | h <;> simp [h]
      have inT3' : ∀ {y}, (y = a ∨ y = c ∨ y = u) → (y = a ∨ y = c ∨ y = u ∨ y = w) := by
        intro y h; rcases h with h | h | h <;> simp [h]
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq] at hiff
      · obtain ⟨w1, w2, w3, d12, d13, d23, he⟩ := nbr_three hG z
        have m1 := (hiff w1).1 ((he w1).2 (Or.inl rfl))
        have m2 := (hiff w2).1 ((he w2).2 (Or.inr (Or.inl rfl)))
        have m3 := (hiff w3).1 ((he w3).2 (Or.inr (Or.inr rfl)))
        have m1' : w1 = a ∨ w1 = c := by tauto
        have m2' : w2 = a ∨ w2 = c := by tauto
        have m3' : w3 = a ∨ w3 = c := by tauto
        exact pigeon23 m1' m2' m3' d12 d13 d23
      · exact hzT (inT3' (cQ z ((hiff c).2 (Or.inr (Or.inl rfl)))
          ((hiff w).2 (Or.inr (Or.inr rfl)))))
      · exact hzT (inT3 (cP z ((hiff c).2 (Or.inr (Or.inr rfl)))
          ((hiff u).2 (Or.inr (Or.inl rfl)))))
      · rcases (hiff c).1 hz.symm with h | h | h
        · exact hca h
        · exact hcu h
        · exact hcw h
  obtain ⟨w1, w2, w3, d12, d13, d23, he⟩ := nbr_three hG c
  exact d12 ((key w1 ((he w1).2 (Or.inl rfl))).trans
    (key w2 ((he w2).2 (Or.inr (Or.inl rfl)))).symm)

end BaseF
end Q36

namespace Q36
open SimpleGraph
section BaseL3

set_option maxHeartbeats 4000000 in
theorem l3base : (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ zZv, (G.neighborSet zZv).ncard = 3) → G.IsEdgeConnected 3 → (∀ zZZ, ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (zZZ : Set _) ∧ zZy ∉ (zZZ : Set _)}).encard ≤ 3 → ∀ zZa zZb zZc zZd, zZa ∈ zZZ → zZb ∈ zZZ → zZa ≠ zZb → zZc ∉ zZZ → zZd ∉ zZZ → zZc ≠ zZd → False) → ∀ a x1 x2 x3 x4 : V, x1 ≠ a → x2 ≠ a → x3 ≠ a → x4 ≠ a → (Fintype.card V < 5 ∨ ∀ p q, G.Adj p q → (p = a ∨ p = x1 ∨ p = x2 ∨ p = x3 ∨ p = x4) ∨ (q = a ∨ q = x1 ∨ q = x2 ∨ q = x3 ∨ q = x4)) → (∃ (zZP : G.Walk x1 x2) (zZQ : G.Walk x3 x4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({a}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({a}) : Set _))) := by
  intro V _ _ G _ hG hc hN a x1 x2 x3 x4 n1 n2 n3 n4 hb
  by_cases e : x1 = x2 ∨ G.Adj x1 x2 ∨
      (x1 ≠ x2 ∧ ∃ y, G.Adj x1 y ∧ G.Adj y x2 ∧ y ≠ a ∧ y ≠ x3 ∧ y ≠ x4)
  · exact link2_easy hG hc n1 n2 n3 n4 e
  by_cases e' : x3 = x4 ∨ G.Adj x3 x4 ∨
      (x3 ≠ x4 ∧ ∃ y, G.Adj x3 y ∧ G.Adj y x4 ∧ y ≠ a ∧ y ≠ x1 ∧ y ≠ x2)
  · exact (Link2.swap (link2_easy hG hc n3 n4 n1 n2 e'))
  exfalso
  have d12 : x1 ≠ x2 := fun h => e (Or.inl h)
  have a12 : ¬ G.Adj x1 x2 := fun h => e (Or.inr (Or.inl h))
  have d34 : x3 ≠ x4 := fun h => e' (Or.inl h)
  have a34 : ¬ G.Adj x3 x4 := fun h => e' (Or.inr (Or.inl h))
  have cP : ∀ y, G.Adj y x1 → G.Adj y x2 → y = a ∨ y = x3 ∨ y = x4 := by
    intro y h1 h2
    by_contra hy; push Not at hy
    exact e (Or.inr (Or.inr ⟨d12, y, h1.symm, h2, hy.1, hy.2.1, hy.2.2⟩))
  have cQ : ∀ y, G.Adj y x3 → G.Adj y x4 → y = a ∨ y = x1 ∨ y = x2 := by
    intro y h1 h2
    by_contra hy; push Not at hy
    exact e' (Or.inr (Or.inr ⟨d34, y, h1.symm, h2, hy.1, hy.2.1, hy.2.2⟩))
  rcases hb with h5 | hT
  · exact a12 (all_adj_small hG h5 d12)
  by_cases o13 : x1 = x3
  · subst o13
    exact overlap_core hG (c := x1) (u := x2) (w := x4) n1 d12 d34 a12 a34
      (fun y h1 h2 => by have := cP y h1 h2; tauto) (fun y h1 h2 => by have := cQ y h1 h2; tauto)
      (fun y z h => by have := hT y z h; tauto)
  by_cases o14 : x1 = x4
  · subst o14
    exact overlap_core hG (c := x1) (u := x2) (w := x3) n1 d12 (Ne.symm d34) a12
      (fun h => a34 h.symm) (fun y h1 h2 => by have := cP y h1 h2; tauto)
      (fun y h1 h2 => by have := cQ y h2 h1; tauto) (fun y z h => by have := hT y z h; tauto)
  by_cases o23 : x2 = x3
  · subst o23
    exact overlap_core hG (c := x2) (u := x1) (w := x4) n2 (Ne.symm d12) d34
      (fun h => a12 h.symm) a34 (fun y h1 h2 => by have := cP y h2 h1; tauto)
      (fun y h1 h2 => by have := cQ y h1 h2; tauto) (fun y z h => by have := hT y z h; tauto)
  by_cases o24 : x2 = x4
  · subst o24
    exact overlap_core hG (c := x2) (u := x1) (w := x3) n2 (Ne.symm d12) (Ne.symm d34)
      (fun h => a12 h.symm) (fun h => a34 h.symm) (fun y h1 h2 => by have := cP y h2 h1; tauto)
      (fun y h1 h2 => by have := cQ y h2 h1; tauto) (fun y z h => by have := hT y z h; tauto)
  have hT' : ∀ u v, G.Adj u v → (u = a ∨ u = x1 ∨ u = x2 ∨ u = x3 ∨ u = x4) ∨ (v = a ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ v = x4) := hT
  by_cases hex : ∃ n, ¬ (n = a ∨ n = x1 ∨ n = x2 ∨ n = x3 ∨ n = x4)
  · obtain ⟨n, hn⟩ := hex
    have hout : ∀ z, G.Adj n z → z = a ∨ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4 := by
      intro z hz
      rcases hT' n z hz with h | h
      · exact absurd h hn
      · exact h
    obtain ⟨-, p, q, hp, hq, hiff⟩ := out_nbrs hG hout
      (fun h => hn (by have := cP n h.1 h.2; skip; tauto))
      (fun h => hn (by have := cQ n h.1 h.2; skip; tauto))
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact disj_core hG hN (Ne.symm n1) (Ne.symm n2) (Ne.symm n3) (Ne.symm n4) d12 o13 o14 o23 o24
        d34 (fun u v h => by have := hT' u v h; skip; tauto) a12 a34
        (fun y h1 h2 => by have := cP y h1 h2; skip; tauto)
        (fun y h1 h2 => by have := cQ y h1 h2; skip; tauto)
        (n := n) (by skip; tauto) hiff
    · exact disj_core hG hN (Ne.symm n1) (Ne.symm n2) (Ne.symm n4) (Ne.symm n3) d12 o14 o13 o24 o23
        (Ne.symm d34) (fun u v h => by have := hT' u v h; skip; tauto) a12
        (fun h => a34 h.symm)
        (fun y h1 h2 => by have := cP y h1 h2; skip; tauto)
        (fun y h1 h2 => by have := cQ y h2 h1; skip; tauto)
        (n := n) (by skip; tauto) hiff
    · exact disj_core hG hN (Ne.symm n2) (Ne.symm n1) (Ne.symm n3) (Ne.symm n4) (Ne.symm d12)
        o23 o24 o13 o14 d34 (fun u v h => by have := hT' u v h; skip; tauto)
        (fun h => a12 h.symm) a34
        (fun y h1 h2 => by have := cP y h2 h1; skip; tauto)
        (fun y h1 h2 => by have := cQ y h1 h2; skip; tauto)
        (n := n) (by skip; tauto) hiff
    · exact disj_core hG hN (Ne.symm n2) (Ne.symm n1) (Ne.symm n4) (Ne.symm n3) (Ne.symm d12)
        o24 o23 o14 o13 (Ne.symm d34) (fun u v h => by have := hT' u v h; skip; tauto)
        (fun h => a12 h.symm) (fun h => a34 h.symm)
        (fun y h1 h2 => by have := cP y h2 h1; skip; tauto)
        (fun y h1 h2 => by have := cQ y h2 h1; skip; tauto)
        (n := n) (by skip; tauto) hiff
  · push Not at hex
    have nbq : ∀ v u1 u2, v ≠ u1 → v ≠ u2 → ¬ G.Adj v u1 → ¬ G.Adj v u2 →
        ((v = a ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ v = x4)) → ∀ z, G.Adj v z → z ≠ u1 → z ≠ u2 → (z = a ∨ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = x4) := by
      intro v u1 u2 _ _ _ _ _ z _ _ _; exact hex z
    have f1 : G.Adj x1 a := adj_of_three hG (u2 := x3) (u3 := x4) (fun z hz => by
      have h := hex z; skip
      have z1 : z ≠ x1 := fun h' => G.loopless.irrefl _ (h' ▸ hz)
      have z2 : z ≠ x2 := fun h' => a12 (h' ▸ hz)
      tauto)
    have f2 : G.Adj x2 a := adj_of_three hG (u2 := x3) (u3 := x4) (fun z hz => by
      have h := hex z; skip
      have z1 : z ≠ x2 := fun h' => G.loopless.irrefl _ (h' ▸ hz)
      have z2 : z ≠ x1 := fun h' => a12 (h' ▸ hz).symm
      tauto)
    have f3 : G.Adj x3 a := adj_of_three hG (u2 := x1) (u3 := x2) (fun z hz => by
      have h := hex z; skip
      have z1 : z ≠ x3 := fun h' => G.loopless.irrefl _ (h' ▸ hz)
      have z2 : z ≠ x4 := fun h' => a34 (h' ▸ hz)
      tauto)
    have f4 : G.Adj x4 a := adj_of_three hG (u2 := x1) (u3 := x2) (fun z hz => by
      have h := hex z; skip
      have z1 : z ≠ x4 := fun h' => G.loopless.irrefl _ (h' ▸ hz)
      have z2 : z ≠ x3 := fun h' => a34 (h' ▸ hz).symm
      tauto)
    exact four_nbrs hG f1 f2 f3 f4 d12 o13 o14 o23 o24 d34

theorem L3_cubic (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) (hc : G.IsEdgeConnected 3) : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : G.Walk zZ1 zZ2) (zZQ : G.Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _))) :=
  L3_all l3base _ V G rfl hG hc

end BaseL3
end Q36

namespace Q36
open SimpleGraph
section Link3L
variable {V : Type*} {G : SimpleGraph V}

lemma nodup3_iff {α : Type*} {l1 l2 l3 : List α} : (l1 ++ l2 ++ l3).Nodup ↔
    l1.Nodup ∧ l2.Nodup ∧ l3.Nodup ∧ (∀ e ∈ l1, e ∉ l2) ∧ (∀ e ∈ l1, e ∉ l3) ∧
      ∀ e ∈ l2, e ∉ l3 := by
  constructor
  · intro h
    rw [List.nodup_append, List.nodup_append] at h
    obtain ⟨⟨h1, h2, h12⟩, h3, h123⟩ := h
    refine ⟨h1, h2, h3, fun e he he' => h12 e he e he' rfl,
      fun e he he' => h123 e (List.mem_append_left _ he) e he' rfl,
      fun e he he' => h123 e (List.mem_append_right _ he) e he' rfl⟩
  · rintro ⟨h1, h2, h3, d12, d13, d23⟩
    exact nodup3 h1 h2 h3 d12 d13 d23

lemma Link3.paths [DecidableEq V] {A : Set V} {s1 t1 s2 t2 s3 t3 : V}
    (h : (∃ (zZP : G.Walk s1 t1) (zZQ : G.Walk s2 t2) (zZR : G.Walk s3 t3), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (A : Set _))) :
    ∃ (P : G.Walk s1 t1) (Q : G.Walk s2 t2) (R : G.Walk s3 t3), P.IsPath ∧ Q.IsPath ∧ R.IsPath ∧
      (P.edges ++ Q.edges ++ R.edges).Nodup ∧
      (∀ v ∈ P.support, v ∉ A) ∧ (∀ v ∈ Q.support, v ∉ A) ∧ ∀ v ∈ R.support, v ∉ A := by
  obtain ⟨P, Q, R, hn, h1, h2, h3⟩ := h
  rw [nodup3_iff] at hn
  obtain ⟨-, -, -, d12, d13, d23⟩ := hn
  refine ⟨P.bypass, Q.bypass, R.bypass, P.bypass_isPath, Q.bypass_isPath, R.bypass_isPath, ?_,
    fun v hv => h1 v (P.support_bypass_subset hv), fun v hv => h2 v (Q.support_bypass_subset hv),
    fun v hv => h3 v (R.support_bypass_subset hv)⟩
  rw [nodup3_iff]
  refine ⟨P.bypass_isPath.isTrail.edges_nodup, Q.bypass_isPath.isTrail.edges_nodup,
    R.bypass_isPath.isTrail.edges_nodup, fun e he he' => d12 e (P.edges_bypass_subset he)
    (Q.edges_bypass_subset he'), fun e he he' => d13 e (P.edges_bypass_subset he)
    (R.edges_bypass_subset he'), fun e he he' => d23 e (Q.edges_bypass_subset he)
    (R.edges_bypass_subset he')⟩

variable [DecidableEq V] [DecidableRel G.Adj] {p q x1 x2 y1 y2 : V}

theorem link3_of_supp (D : (G.Adj p q ∧ (∀ zZz, G.Adj p zZz ↔ zZz = q ∨ zZz = x1 ∨ zZz = x2) ∧ (∀ zZz, G.Adj q zZz ↔ zZz = p ∨ zZz = y1 ∨ zZz = y2) ∧ x1 ≠ x2 ∧ y1 ≠ y2 ∧ ¬ G.Adj x1 x2 ∧ ¬ G.Adj y1 y2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ y1 ≠ p ∧ y2 ≠ p ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2)) {A : Set V}
    {s1 t1 s2 t2 s3 t3 : {x : V // x ≠ p ∧ x ≠ q}}
    (hL : (∃ (zZP : (((Classical.choose supp_ex G p q))).Walk s1 t1) (zZQ : (((Classical.choose supp_ex G p q))).Walk s2 t2) (zZR : (((Classical.choose supp_ex G p q))).Walk s3 t3), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (((Subtype.val ⁻¹' A)) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (((Subtype.val ⁻¹' A)) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (((Subtype.val ⁻¹' A)) : Set _))) (hpA : p ∉ A) (hqA : q ∉ A) :
    (∃ (zZP : G.Walk s1 t1) (zZQ : G.Walk s2 t2) (zZR : G.Walk s3 t3), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (A : Set _)) := by
  obtain ⟨P, Q, R, hn, hPA, hQA, hRA⟩ := hL
  obtain ⟨r1, s1r, e1⟩ := supp_lift_walk D P
  obtain ⟨r2, s2r, e2⟩ := supp_lift_walk D Q
  obtain ⟨r3, s3r, e3⟩ := supp_lift_walk D R
  rw [nodup3_iff] at hn
  obtain ⟨n1, n2, n3, d12, d13, d23⟩ := hn
  have av : ∀ {u v : {x : V // x ≠ p ∧ x ≠ q}} (W : ((Classical.choose supp_ex G p q)).Walk u v) (r : G.Walk u v),
      (∀ v ∈ W.support, v ∉ Subtype.val ⁻¹' A) →
      (∀ x ∈ r.support, (∃ y ∈ W.support, (y : V) = x) ∨ x = p ∨ x = q) →
      ∀ x ∈ r.support, x ∉ A := by
    intro u v W r hW hr x hx hxA
    rcases hr x hx with ⟨y, hy, rfl⟩ | rfl | rfl
    · exact hW y hy hxA
    · exact hpA hxA
    · exact hqA hxA
  refine ⟨r1, r2, r3, ?_, av P r1 hPA s1r, av Q r2 hQA s2r, av R r3 hRA s3r⟩
  rw [nodup3_iff, e1, e2, e3]
  refine ⟨supp_lift_nodup (SuppData.pq D) (SuppData.twoP D) (SuppData.twoQ D) P ⟨n1⟩, supp_lift_nodup (SuppData.pq D) (SuppData.twoP D) (SuppData.twoQ D) Q ⟨n2⟩,
    supp_lift_nodup (SuppData.pq D) (SuppData.twoP D) (SuppData.twoQ D) R ⟨n3⟩, ?_, ?_, ?_⟩
  · intro e he he'; exact supp_lift_disjoint (SuppData.pq D) (SuppData.twoP D) (SuppData.twoQ D) P Q d12 he he'
  · intro e he he'; exact supp_lift_disjoint (SuppData.pq D) (SuppData.twoP D) (SuppData.twoQ D) P R d13 he he'
  · intro e he he'; exact supp_lift_disjoint (SuppData.pq D) (SuppData.twoP D) (SuppData.twoQ D) Q R d23 he he'

end Link3L
end Q36

namespace Q36
open SimpleGraph
section Lift3
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma lift_one [Finite V] {A : Set V} {A' : Set (Option X)} {s t : X}
    (P : ((Classical.choose contr_ex G X)).Walk (some s) (some t)) (hP : P.IsPath) (hPA : ∀ v ∈ P.support, v ∉ A')
    (hA : ∀ v (h : v ∈ X), v ∈ A → some ⟨v, h⟩ ∈ A')
    (hconn : none ∉ A' → ∀ c1 c2 : V, c1 ∉ X → c2 ∉ X → ∃ W : G.Walk c1 c2, W.edges.Nodup ∧
      (∀ v ∈ W.support, v ∉ X) ∧ ∀ v ∈ W.support, v ∉ A) :
    ∃ (r : G.Walk s t) (B : List (Sym2 (Option (Xᶜ : Set V)))),
      (r.edges.map ((fun e => (Classical.choose etr_ex X e)))).Perm (P.edges.map Sum.inl ++ B.map Sum.inr) ∧ B.Nodup ∧
      (∀ v ∈ r.support, v ∉ A) ∧ (none ∉ P.support → B = []) := by
  classical
  by_cases n1 : none ∈ P.support
  · obtain ⟨b1, b2, c1, c2, -, hc1, hc2, -, -, -, -, hP'⟩ := liftH_thru P hP n1
    obtain ⟨W, hWn, hWX, hWA⟩ := hconn (fun h => hPA _ n1 h) c1 c2 hc1 hc2
    obtain ⟨r, s1, s2, e⟩ := hP' W
    obtain ⟨B, hB, hBn⟩ := trace_outside W hWX hWn
    exact ⟨r, B, hB ▸ e, hBn, avoid_of_lift hA hPA s1 s2 hWA, fun h => absurd n1 h⟩
  · obtain ⟨r, sX, s1, e⟩ := liftH_in P n1
    refine ⟨r, [], by simp [e], List.nodup_nil, avoid_of_lift (T := []) hA hPA
      (fun v hv => Or.inl (s1 v hv)) (fun v hv => Or.inl (sX v hv)) (by simp), fun _ => rfl⟩

lemma thru_info {s t : X} (P : ((Classical.choose contr_ex G X)).Walk (some s) (some t)) (hP : P.IsPath)
    (n1 : none ∈ P.support) : ∃ b1 b2 : Option X, b1 ≠ b2 ∧ ((Classical.choose contr_ex G X)).Adj b1 none ∧
      ((Classical.choose contr_ex G X)).Adj b2 none ∧ s(b1, none) ∈ P.edges ∧ s(b2, none) ∈ P.edges := by
  obtain ⟨b1, b2, c1, c2, d12, hc1, hc2, a1, a2, m1, m2, -⟩ := liftH_thru P hP n1
  exact ⟨some b1, some b2, by simpa using d12, contr_adj_sn.mpr ⟨c1, hc1, a1⟩,
    contr_adj_sn.mpr ⟨c2, hc2, a2⟩, m1, m2⟩

lemma perm9 {α : Type*} [DecidableEq α] (p b1 q b2 r b3 : List α) :
    ((p ++ b1) ++ (q ++ b2) ++ (r ++ b3)).Perm ((p ++ q ++ r) ++ (b1 ++ b2 ++ b3)) :=
  List.perm_iff_count.mpr (fun x => by simp only [List.count_append]; omega)

theorem lift_link3 [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) {A : Set V} {A' : Set (Option X)}
    {s1 t1 s2 t2 s3 t3 : X}
    (hL : (∃ (zZP : (((Classical.choose contr_ex G X))).Walk ((some s1)) ((some t1))) (zZQ : (((Classical.choose contr_ex G X))).Walk ((some s2)) ((some t2))) (zZR : (((Classical.choose contr_ex G X))).Walk ((some s3)) ((some t3))), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A' : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (A' : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (A' : Set _)))
    (hA : ∀ v (h : v ∈ X), v ∈ A → some ⟨v, h⟩ ∈ A')
    (hconn : none ∉ A' → ∀ c1 c2 : V, c1 ∉ X → c2 ∉ X → ∃ W : G.Walk c1 c2, W.edges.Nodup ∧
      (∀ v ∈ W.support, v ∉ X) ∧ ∀ v ∈ W.support, v ∉ A) :
    (∃ (zZP : G.Walk s1 t1) (zZQ : G.Walk s2 t2) (zZR : G.Walk s3 t3), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (A : Set _)) := by
  classical
  obtain ⟨P, Q, R, hP, hQ, hR, hn, hPA, hQA, hRA⟩ := (Link3.paths hL)
  have hHc := (NT3.props D).1
  have hn' := hn
  rw [nodup3_iff] at hn'
  obtain ⟨-, -, -, d12, d13, d23⟩ := hn'
  have two : ∀ {s t s' t' : X} (P : ((Classical.choose contr_ex G X)).Walk (some s) (some t))
      (Q : ((Classical.choose contr_ex G X)).Walk (some s') (some t')), P.IsPath → Q.IsPath →
      (∀ e ∈ P.edges, e ∉ Q.edges) → none ∈ P.support → none ∈ Q.support → False := by
    intro s t s' t' P Q hP hQ hd h1 h2
    obtain ⟨b1, b2, e12, a1, a2, m1, m2⟩ := thru_info P hP h1
    obtain ⟨b3, b4, e34, a3, a4, m3, m4⟩ := thru_info Q hQ h2
    refine two_thru hHc (l1 := P.edges) (l2 := Q.edges) ?_ a1 a2 a3 a4 e12 e34 m1 m2 m3 m4
    rw [List.nodup_append]
    exact ⟨hP.isTrail.edges_nodup, hQ.isTrail.edges_nodup, fun e he e' he' h => hd e he (h ▸ he')⟩
  obtain ⟨r1, B1, e1, b1n, a1, z1⟩ := lift_one P hP hPA hA hconn
  obtain ⟨r2, B2, e2, b2n, a2, z2⟩ := lift_one Q hQ hQA hA hconn
  obtain ⟨r3, B3, e3, b3n, a3, z3⟩ := lift_one R hR hRA hA hconn
  have hB : (B1 ++ B2 ++ B3).Nodup := by
    by_cases n1 : none ∈ P.support
    · have h2 : B2 = [] := z2 (fun h => two P Q hP hQ d12 n1 h)
      have h3 : B3 = [] := z3 (fun h => two P R hP hR d13 n1 h)
      simpa [h2, h3] using b1n
    · by_cases n2 : none ∈ Q.support
      · have h3 : B3 = [] := z3 (fun h => two Q R hQ hR d23 n2 h)
        simpa [z1 n1, h3] using b2n
      · simpa [z1 n1, z2 n2] using b3n
  refine ⟨r1, r2, r3, ?_, a1, a2, a3⟩
  refine nodup_of_trace (A := P.edges ++ Q.edges ++ R.edges) (B := B1 ++ B2 ++ B3) ?_ hn hB
  rw [List.map_append, List.map_append]
  refine ((e1.append e2).append e3).trans ?_
  simp only [List.map_append]
  exact perm9 _ _ _ _ _ _

end Lift3
end Q36

namespace Q36
open SimpleGraph
section L5base
variable {V : Type*} {G : SimpleGraph V}


variable {A : Set V} {s1 t1 s2 t2 s3 t3 : V}

lemma Link3.swap12 (h : (∃ (zZP : G.Walk s1 t1) (zZQ : G.Walk s2 t2) (zZR : G.Walk s3 t3), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (A : Set _))) : (∃ (zZP : G.Walk s2 t2) (zZQ : G.Walk s1 t1) (zZR : G.Walk s3 t3), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (A : Set _)) := by
  obtain ⟨P, Q, R, hn, h1, h2, h3⟩ := h
  refine ⟨Q, P, R, ?_, h2, h1, h3⟩
  exact (((List.perm_append_comm).append_right _)).nodup_iff.mp hn

lemma Link3.swap23 (h : (∃ (zZP : G.Walk s1 t1) (zZQ : G.Walk s2 t2) (zZR : G.Walk s3 t3), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (A : Set _))) : (∃ (zZP : G.Walk s1 t1) (zZQ : G.Walk s3 t3) (zZR : G.Walk s2 t2), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (A : Set _)) := by
  obtain ⟨P, Q, R, hn, h1, h2, h3⟩ := h
  refine ⟨P, R, Q, ?_, h1, h3, h2⟩
  rw [List.append_assoc] at hn ⊢
  exact ((List.perm_append_comm).append_left _).nodup_iff.mp hn

lemma link3_of_hub {n x y : V} (hx : G.Adj x n) (hy : G.Adj n y) (hxy : x ≠ y)
    (L : (∃ (zZP : G.Walk s2 t2) (zZQ : G.Walk s3 t3), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({n}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({n}) : Set _))) : (∃ (zZP : G.Walk x y) (zZQ : G.Walk s2 t2) (zZR : G.Walk s3 t3), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)) := by
  obtain ⟨P, Q, hn, h1, h2⟩ := L
  refine ⟨Walk.cons hx (Walk.cons hy Walk.nil), P, Q, ?_, by simp, by simp, by simp⟩
  have key : ∀ {u v} (W : G.Walk u v), (∀ v ∈ W.support, v ∉ ({n} : Set V)) →
      ∀ e ∈ W.edges, n ∉ e := by
    intro u v W hW e he hne
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hne
    exact hW n (W.fst_mem_support_of_mem_edges he) rfl
  have hn' := hn
  rw [List.nodup_append] at hn'
  obtain ⟨n1, n2, d⟩ := hn'
  rw [nodup3_iff]
  refine ⟨?_, n1, n2, ?_, ?_, fun e he e' => d e he e e' rfl⟩
  · have : s(x, n) ≠ s(n, y) := by
      intro h
      rcases Sym2.eq_iff.mp h with h | h
      · exact G.loopless.irrefl x (h.1 ▸ hx)
      · exact hxy h.1
    simp [this]
  · intro e he he'
    have : n ∈ e := by simp at he; rcases he with rfl | rfl <;> simp
    exact key P h1 e he' this
  · intro e he he'
    have : n ∈ e := by simp at he; rcases he with rfl | rfl <;> simp
    exact key Q h2 e he' this

lemma link3_edges {a b c d : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) : (∃ (zZP : G.Walk a b) (zZQ : G.Walk b c) (zZR : G.Walk c d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)) := by
  refine ⟨Walk.cons h1 Walk.nil, Walk.cons h2 Walk.nil, Walk.cons h3 Walk.nil, ?_, by simp,
    by simp, by simp⟩
  have e1 : s(a, b) ≠ s(b, c) := by
    intro h; rcases Sym2.eq_iff.mp h with h | h
    · exact G.loopless.irrefl a (h.1 ▸ h1)
    · exact hac h.1
  have e2 : s(a, b) ≠ s(c, d) := by
    intro h; rcases Sym2.eq_iff.mp h with h | h
    · exact hac h.1
    · exact had h.1
  have e3 : s(b, c) ≠ s(c, d) := by
    intro h; rcases Sym2.eq_iff.mp h with h | h
    · exact G.loopless.irrefl b (h.1 ▸ h2)
    · exact hbd h.1
  simp [e1, e2, e3]

end L5base
section L5base2
variable {V : Type} {G : SimpleGraph V}

theorem l5base [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3))
    (hc : G.IsEdgeConnected 3) {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d)
    (hT : ∀ p q, G.Adj p q → (p = a ∨ p = b ∨ p = c ∨ p = d) ∨ (q = a ∨ q = b ∨ q = c ∨ q = d)) :
    (∃ (zZP : G.Walk a b) (zZQ : G.Walk b c) (zZR : G.Walk c d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)) := by
  have L := L3_cubic V G hG hc
  by_cases hex : ∃ n, ¬ (n = a ∨ n = b ∨ n = c ∨ n = d)
  · obtain ⟨n, hn⟩ := hex
    push Not at hn
    obtain ⟨na, nbq, nc, nd⟩ := hn
    have hN : ∀ z, G.Adj n z → z = a ∨ z = b ∨ z = c ∨ z = d := by
      intro z hz
      rcases hT n z hz with h | h
      · exfalso; rcases h with h | h | h | h <;> contradiction
      · exact h
    obtain ⟨w1, w2, w3, d12, d13, d23, he⟩ := nbr_three hG n
    have m1 := hN w1 ((he w1).2 (Or.inl rfl))
    have m2 := hN w2 ((he w2).2 (Or.inr (Or.inl rfl)))
    have m3 := hN w3 ((he w3).2 (Or.inr (Or.inr rfl)))
    by_cases B : G.Adj n b
    · by_cases A : G.Adj n a
      · exact link3_of_hub A.symm B hab (L n b c c d (Ne.symm nbq) (Ne.symm nc) (Ne.symm nc)
          (Ne.symm nd))
      by_cases C : G.Adj n c
      · exact Link3.swap12 (link3_of_hub B.symm C hbc (L n a b c d (Ne.symm na) (Ne.symm nbq) (Ne.symm nc)
          (Ne.symm nd)))
      exfalso
      have r : ∀ {w}, G.Adj n w → (w = a ∨ w = b ∨ w = c ∨ w = d) → w = b ∨ w = d := by
        intro w hw h
        rcases h with rfl | rfl | rfl | rfl
        · exact absurd hw A
        · exact Or.inl rfl
        · exact absurd hw C
        · exact Or.inr rfl
      exact pigeon23 (r ((he w1).2 (Or.inl rfl)) m1) (r ((he w2).2 (Or.inr (Or.inl rfl))) m2)
        (r ((he w3).2 (Or.inr (Or.inr rfl))) m3) d12 d13 d23
    · by_cases C : G.Adj n c
      · by_cases D : G.Adj n d
        · exact Link3.swap23 (Link3.swap12 (link3_of_hub C.symm D hcd (L n a b b c (Ne.symm na) (Ne.symm nbq) (Ne.symm nbq)
            (Ne.symm nc))))
        exfalso
        have r : ∀ {w}, G.Adj n w → (w = a ∨ w = b ∨ w = c ∨ w = d) → w = a ∨ w = c := by
          intro w hw h
          rcases h with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hw B
          · exact Or.inr rfl
          · exact absurd hw D
        exact pigeon23 (r ((he w1).2 (Or.inl rfl)) m1) (r ((he w2).2 (Or.inr (Or.inl rfl))) m2)
          (r ((he w3).2 (Or.inr (Or.inr rfl))) m3) d12 d13 d23
      · exfalso
        have r : ∀ {w}, G.Adj n w → (w = a ∨ w = b ∨ w = c ∨ w = d) → w = a ∨ w = d := by
          intro w hw h
          rcases h with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hw B
          · exact absurd hw C
          · exact Or.inr rfl
        exact pigeon23 (r ((he w1).2 (Or.inl rfl)) m1) (r ((he w2).2 (Or.inr (Or.inl rfl))) m2)
          (r ((he w3).2 (Or.inr (Or.inr rfl))) m3) d12 d13 d23
  · push Not at hex
    have hv : ∀ v z, G.Adj v z → z = a ∨ z = b ∨ z = c ∨ z = d := fun _ z _ => hex z
    have had : a ≠ d := by
      rintro rfl
      obtain ⟨w1, w2, w3, d12, d13, d23, he⟩ := nbr_three hG a
      have r : ∀ {w}, G.Adj a w → w = b ∨ w = c := by
        intro w hw
        rcases hex w with rfl | h | h | rfl
        · exact absurd hw (G.loopless.irrefl _)
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd hw (G.loopless.irrefl _)
      exact pigeon23 (r ((he w1).2 (Or.inl rfl))) (r ((he w2).2 (Or.inr (Or.inl rfl))))
        (r ((he w3).2 (Or.inr (Or.inr rfl)))) d12 d13 d23
    have h1 : G.Adj a b := adj_of_three hG (u2 := c) (u3 := d) (fun z hz => by
      rcases hex z with rfl | h | h | h
      · exact absurd hz (G.loopless.irrefl _)
      all_goals tauto)
    have h2 : G.Adj b c := adj_of_three hG (u2 := a) (u3 := d) (fun z hz => by
      rcases hex z with h | rfl | h | h
      · tauto
      · exact absurd hz (G.loopless.irrefl _)
      all_goals tauto)
    have h3 : G.Adj c d := adj_of_three hG (u2 := a) (u3 := b) (fun z hz => by
      rcases hex z with h | h | rfl | h
      · tauto
      · tauto
      · exact absurd hz (G.loopless.irrefl _)
      · tauto)
    exact link3_edges h1 h2 h3 hac had hbd

end L5base2
end Q36

namespace Q36
open SimpleGraph
section L5ind

theorem L5_of_supp {V : Type*} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {p q x1 x2 y1 y2 : V} (D : (G.Adj p q ∧ (∀ zZz, G.Adj p zZz ↔ zZz = q ∨ zZz = x1 ∨ zZz = x2) ∧ (∀ zZz, G.Adj q zZz ↔ zZz = p ∨ zZz = y1 ∨ zZz = y2) ∧ x1 ≠ x2 ∧ y1 ≠ y2 ∧ ¬ G.Adj x1 x2 ∧ ¬ G.Adj y1 y2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ y1 ≠ p ∧ y2 ≠ p ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2)) (hL : (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : ((((Classical.choose supp_ex G p q)))).Walk zZa zZb) (zZQ : ((((Classical.choose supp_ex G p q)))).Walk zZb zZc) (zZR : ((((Classical.choose supp_ex G p q)))).Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)))) {a b c d : V}
    (ha : a ≠ p ∧ a ≠ q) (hb : b ≠ p ∧ b ≠ q) (hc : c ≠ p ∧ c ≠ q) (hd : d ≠ p ∧ d ≠ q)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (∃ (zZP : G.Walk a b) (zZQ : G.Walk b c) (zZR : G.Walk c d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)) := by
  have := hL ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ (fun h => hab (congrArg Subtype.val h))
    (fun h => hac (congrArg Subtype.val h)) (fun h => hbc (congrArg Subtype.val h))
    (fun h => hbd (congrArg Subtype.val h)) (fun h => hcd (congrArg Subtype.val h))
  refine link3_of_supp D (A := ∅) (s1 := ⟨a, ha⟩) (t1 := ⟨b, hb⟩) (s2 := ⟨b, hb⟩)
    (t2 := ⟨c, hc⟩) (s3 := ⟨c, hc⟩) (t3 := ⟨d, hd⟩) ?_ (by simp) (by simp)
  rw [Set.preimage_empty]; exact this


theorem L5_all (hstep : (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (X : Set V), ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd) → (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : ((((Classical.choose contr_ex G X)))).Walk zZa zZb) (zZQ : ((((Classical.choose contr_ex G X)))).Walk zZb zZc) (zZR : ((((Classical.choose contr_ex G X)))).Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _))) → (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZa zZb) (zZQ : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZb zZc) (zZR : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _))) → (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : ((((Classical.choose contr_ex G Xᶜᶜ)))).Walk zZa zZb) (zZQ : ((((Classical.choose contr_ex G Xᶜᶜ)))).Walk zZb zZc) (zZR : ((((Classical.choose contr_ex G Xᶜᶜ)))).Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _))) → (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : G.Walk zZa zZb) (zZQ : G.Walk zZb zZc) (zZR : G.Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _))))) : ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n → (∀ zZv, (G.neighborSet zZv).ncard = 3) →
    G.IsEdgeConnected 3 → (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : G.Walk zZa zZb) (zZQ : G.Walk zZb zZc) (zZR : G.Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G _ hn hG hc
  subst hn
  have IH : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < Fintype.card V →
      (∀ zZv, (H.neighborSet zZv).ncard = 3) → H.IsEdgeConnected 3 → (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : H.Walk zZa zZb) (zZQ : H.Walk zZb zZc) (zZR : H.Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _))) := by
    intro W _ H hW hH hHc
    classical
    exact ih _ hW W H rfl hH hHc
  by_cases hN : (∀ zZZ, ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (zZZ : Set _) ∧ zZy ∉ (zZZ : Set _)}).encard ≤ 3 → ∀ zZa zZb zZc zZd, zZa ∈ zZZ → zZb ∈ zZZ → zZa ≠ zZb → zZc ∉ zZZ → zZd ∉ zZZ → zZc ≠ zZd → False)
  · intro a b c d hab hac hbc hbd hcd
    let T : V → Prop := fun p => p = a ∨ p = b ∨ p = c ∨ p = d
    by_cases hb : ∀ p q, G.Adj p q → T p ∨ T q
    · exact l5base hG hc hab hac hbc hbd hcd hb
    · push Not at hb
      obtain ⟨p, q, hpq, hp, hq⟩ := hb
      simp only [T, not_or] at hp hq
      have h5 : 5 ≤ Fintype.card V := five_le_card hab hac (fun h => hp.1 h.symm)
        (fun h => hq.1 h.symm) hbc (fun h => hp.2.1 h.symm) (fun h => hq.2.1 h.symm)
        (fun h => hp.2.2.1 h.symm) (fun h => hq.2.2.1 h.symm) (G.ne_of_adj hpq)
      obtain ⟨y1, y2, z1, z2, D, hnt⟩ := suppData_of hG hc hN h5 hpq
      have hS : (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : ((((Classical.choose supp_ex G p q)))).Walk zZa zZb) (zZQ : ((((Classical.choose supp_ex G p q)))).Walk zZb zZc) (zZR : ((((Classical.choose supp_ex G p q)))).Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _))) := IH _ ((Classical.choose supp_ex G p q))
        (Fintype.card_subtype_lt (p := fun v => v ≠ p ∧ v ≠ q) (x := p) (by simp))
        (supp_cubic D hG) (supp_isEdgeConnected D hc hnt)
      exact L5_of_supp D hS ⟨fun h => hp.1 h.symm, fun h => hq.1 h.symm⟩
        ⟨fun h => hp.2.1 h.symm, fun h => hq.2.1 h.symm⟩
        ⟨fun h => hp.2.2.1 h.symm, fun h => hq.2.2.1 h.symm⟩
        ⟨fun h => hp.2.2.2 h.symm, fun h => hq.2.2.2 h.symm⟩ hab hac hbc hbd hcd
  · skip
    push Not at hN
    obtain ⟨Z, h3, a, b, c, d, ha, hb, hab, hc', hd, hcd, -⟩ := hN
    classical
    have D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ Z ∧ zZb ∈ Z ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ Z ∧ zZd ∉ Z ∧ zZc ≠ zZd) := ⟨hG, hc, h3, ⟨a, b, ha, hb, hab⟩, ⟨c, d, hc', hd, hcd⟩⟩
    obtain ⟨hHc, hHe, hKc, hKe⟩ := (NT3.props D)
    obtain ⟨-, -, hKc', hKe'⟩ := (NT3.props (NT3.compl D))
    refine hstep V G Z D (IH _ _ (card_option_lt Z hc' hd hcd) hHc hHe)
      (IH _ _ (card_option_lt Zᶜ (c := a) (d := b) (by simpa using ha) (by simpa using hb) hab)
        hKc hKe) ?_
    refine IH _ _ ?_ hKc' hKe'
    exact card_option_lt Zᶜᶜ (by simpa using hc') (by simpa using hd) hcd

end L5ind
end Q36

namespace Q36
open SimpleGraph
section L5c1
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma Link3.rev {A : Set V} {a b c d : V} (h : (∃ (zZP : G.Walk a b) (zZQ : G.Walk b c) (zZR : G.Walk c d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (A : Set _))) : (∃ (zZP : G.Walk d c) (zZQ : G.Walk c b) (zZR : G.Walk b a), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (A : Set _)) := by
  obtain ⟨P, Q, R, hn, h1, h2, h3⟩ := h
  refine ⟨R.reverse, Q.reverse, P.reverse, ?_, by simpa using h3, by simpa using h2,
    by simpa using h1⟩
  rw [nodup3_iff] at hn ⊢
  obtain ⟨n1, n2, n3, d12, d13, d23⟩ := hn
  simp only [Walk.edges_reverse, List.nodup_reverse, List.mem_reverse]
  exact ⟨n3, n2, n1, fun e h h' => d23 e h' h, fun e h h' => d13 e h' h,
    fun e h h' => d12 e h' h⟩

lemma L5_XXXX [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : ((((Classical.choose contr_ex G X)))).Walk zZa zZb) (zZQ : ((((Classical.choose contr_ex G X)))).Walk zZb zZc) (zZR : ((((Classical.choose contr_ex G X)))).Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)))) {a b c d : V}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (∃ (zZP : G.Walk a b) (zZQ : G.Walk b c) (zZR : G.Walk c d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)) := by
  refine lift_link3 (s1 := ⟨a, ha⟩) (t1 := ⟨b, hb⟩) (s2 := ⟨b, hb⟩) (t2 := ⟨c, hc⟩)
    (s3 := ⟨c, hc⟩) (t3 := ⟨d, hd⟩) D (A' := ∅)
    (hH _ _ _ _ (by simpa using hab) (by simpa using hac) (by simpa using hbc)
      (by simpa using hbd) (by simpa using hcd)) (by simp) ?_
  intro _ c1 c2 hc1 hc2
  obtain ⟨W, hW, hWX⟩ := NT3.inside (NT3.compl D) (p := c1) (q := c2) hc1 hc2
  exact ⟨W, hW.isTrail.edges_nodup, hWX, by simp⟩

end L5c1
end Q36

namespace Q36
open SimpleGraph
section FanL
variable {V : Type*} {G : SimpleGraph V} {X : Set V}


lemma partner_ne [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) {b1 b2 : X} {c1 c2 : V} (hb : b1 ≠ b2)
    (h1 : G.Adj b1 c1) (h2 : G.Adj b2 c2) (hc1 : c1 ∉ X) : c1 ≠ c2 := by
  rintro rfl
  exact hb (Subtype.ext ((NT3.uniq (NT3.compl D)) c1 hc1 b1 b2 (by simpa using b1.2) (by simpa using b2.2)
    h1.symm h2.symm))

lemma partner_eq [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) {b1 b2 : X} {c : V} (h1 : G.Adj b1 c)
    (h2 : G.Adj b2 c) (hc : c ∉ X) : b1 = b2 := by
  by_contra h; exact partner_ne D h h1 h2 hc rfl

lemma bdry_of_adj {b : X} {c : V} (h : G.Adj b c) (hc : c ∉ X) : c ∈ {zZx | zZx ∈ (Xᶜ : Set _) ∧ ∃ zZy, zZy ∉ (Xᶜ : Set _) ∧ G.Adj zZx zZy} :=
  ⟨hc, b, by simpa using b.2, h.symm⟩

variable {y : V} {R : ∀ γ, γ ∈ {zZx | zZx ∈ (Xᶜ : Set _) ∧ ∃ zZy, zZy ∉ (Xᶜ : Set _) ∧ G.Adj zZx zZy} → G.Walk y γ}

lemma PortsIn.disj [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd))
    (hRd : ∀ β hβ β' hβ', β ≠ β' → ∀ e ∈ (R β hβ).edges, e ∉ (R β' hβ').edges)
    {p q p' q' : Option X} {w : ((Classical.choose contr_ex G X)).Walk p q} {w' : ((Classical.choose contr_ex G X)).Walk p' q'}
    {L L' : List (Sym2 V)} (h : (∀ zZe ∈ L, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ w.edges)) (h' : (∀ zZe ∈ L', ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ w'.edges))
    (hd : ∀ e ∈ w.edges, e ∉ w'.edges) : ∀ e ∈ L, e ∉ L' := by
  intro e he he'
  obtain ⟨γ, hγ, e1, β, a1, m1⟩ := h e he
  obtain ⟨γ', hγ', e2, β', a2, m2⟩ := h' e he'
  by_cases hg : γ = γ'
  · subst hg
    have := partner_eq D a1 a2 hγ.1
    subst this
    exact hd _ m1 m2
  · exact hRd γ hγ γ' hγ' hg e e1 e2

variable (hR : ∀ γ hγ, (R γ hγ).IsPath ∧ ∀ v ∈ (R γ hγ).support, v ∈ Xᶜ)
  (hRd : ∀ β hβ β' hβ', β ≠ β' → ∀ e ∈ (R β hβ).edges, e ∉ (R β' hβ').edges)
include hR

lemma fan_out_edges (γ hγ) : ∀ e ∈ (R γ hγ).edges, ∀ v ∈ e, v ∉ X :=
  fun e he v hv => (hR γ hγ).2 v ((R γ hγ).mem_support_of_mem_edges he hv)

include hRd in

lemma flift_ss [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) {s t : X} (w : ((Classical.choose contr_ex G X)).Walk (some s) (some t))
    (hw : w.IsPath) : ∃ (r : G.Walk s t) (L : List (Sym2 V)),
      (r.edges.map ((fun e => (Classical.choose etr_ex X e)))).Perm (w.edges.map Sum.inl ++ L.map ((fun e => (Classical.choose etr_ex X e)))) ∧ L.Nodup ∧
      (∀ e ∈ L, ∀ v ∈ e, v ∉ X) ∧ (∀ zZe ∈ L, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ w.edges) ∧
      ∀ v ∈ r.support, (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) ∈ w.support ∨ v ∉ X := by
  classical
  by_cases n1 : none ∈ w.support
  · obtain ⟨b1, b2, c1, c2, d12, hc1, hc2, a1, a2, m1, m2, hw'⟩ := liftH_thru w hw n1
    have g1 := bdry_of_adj a1 hc1
    have g2 := bdry_of_adj a2 hc2
    obtain ⟨r, hrs, -, e⟩ := hw' ((R c1 g1).reverse.append (R c2 g2))
    have cc := partner_ne D d12 a1 a2 hc1
    refine ⟨r, (R c1 g1).edges.reverse ++ (R c2 g2).edges, by simpa using e, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨List.nodup_reverse.mpr (hR c1 g1).1.isTrail.edges_nodup,
        (hR c2 g2).1.isTrail.edges_nodup, ?_⟩
      intro e he e' he' h; subst h
      exact hRd c1 g1 c2 g2 cc e (List.mem_reverse.mp he) he'
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact fan_out_edges hR c1 g1 e (List.mem_reverse.mp he)
      · exact fan_out_edges hR c2 g2 e he
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact ⟨c1, g1, List.mem_reverse.mp he, b1, a1, m1⟩
      · exact ⟨c2, g2, he, b2, a2, m2⟩
    · intro v hv
      rcases hrs v hv with h | h
      · exact Or.inl h
      · right
        simp only [Walk.support_append, Walk.support_reverse, List.mem_append,
          List.mem_reverse] at h
        rcases h with h | h
        · simpa using (hR c1 g1).2 v h
        · simpa using (hR c2 g2).2 v (List.mem_of_mem_tail h)
  · obtain ⟨r, -, hs, e⟩ := liftH_in w n1
    exact ⟨r, [], by simp [e], List.nodup_nil, by simp, by simp [],
      fun v hv => Or.inl (hs v hv)⟩

lemma flift_sn {s : X} (w : ((Classical.choose contr_ex G X)).Walk (some s) none) (hw : w.IsPath) :
    ∃ (r : G.Walk s y) (L : List (Sym2 V)),
      (r.edges.map ((fun e => (Classical.choose etr_ex X e)))).Perm (w.edges.map Sum.inl ++ L.map ((fun e => (Classical.choose etr_ex X e)))) ∧ L.Nodup ∧
      (∀ e ∈ L, ∀ v ∈ e, v ∉ X) ∧ (∀ zZe ∈ L, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ w.edges) ∧
      ∀ v ∈ r.support, (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) ∈ w.support ∨ v ∉ X := by
  obtain ⟨b, c, hc, hbc, hm, r, -, hs, e⟩ := liftH_out w hw
  have g := bdry_of_adj hbc hc
  refine ⟨r.append (R c g).reverse, (R c g).edges.reverse, ?_,
    List.nodup_reverse.mpr (hR c g).1.isTrail.edges_nodup, ?_, ?_, ?_⟩
  · rw [Walk.edges_append, List.map_append, e, Walk.edges_reverse]
  · intro e he; exact fan_out_edges hR c g e (List.mem_reverse.mp he)
  · intro e he; exact ⟨c, g, List.mem_reverse.mp he, b, hbc, hm⟩
  · intro v hv
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv
    rcases hv with h | h
    · exact Or.inl (hs v h)
    · right; simpa using (hR c g).2 v h

lemma flift_ns {s : X} (w : ((Classical.choose contr_ex G X)).Walk none (some s)) (hw : w.IsPath) :
    ∃ (r : G.Walk y s) (L : List (Sym2 V)),
      (r.edges.map ((fun e => (Classical.choose etr_ex X e)))).Perm (w.edges.map Sum.inl ++ L.map ((fun e => (Classical.choose etr_ex X e)))) ∧ L.Nodup ∧
      (∀ e ∈ L, ∀ v ∈ e, v ∉ X) ∧ (∀ zZe ∈ L, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ w.edges) ∧
      ∀ v ∈ r.support, (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) ∈ w.support ∨ v ∉ X := by
  obtain ⟨r, L, e, n, o, p, q⟩ := flift_sn hR w.reverse hw.reverse
  refine ⟨r.reverse, L, ?_, n, o, fun e he => ?_, fun v hv => ?_⟩
  · rw [Walk.edges_reverse, List.map_reverse]
    refine (List.reverse_perm _).trans (e.trans ?_)
    rw [Walk.edges_reverse, List.map_reverse]
    exact (List.reverse_perm _).append_right _
  · obtain ⟨γ, hγ, h1, β, h2, h3⟩ := p e he
    exact ⟨γ, hγ, h1, β, h2, by simpa using h3⟩
  · rw [Walk.support_reverse, List.mem_reverse] at hv
    simpa using q v hv

omit hR in

lemma assemble3 [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd))
    (hRd : ∀ β hβ β' hβ', β ≠ β' → ∀ e ∈ (R β hβ).edges, e ∉ (R β' hβ').edges)
    {p1 q1 p2 q2 p3 q3 : Option X} {w1 : ((Classical.choose contr_ex G X)).Walk p1 q1} {w2 : ((Classical.choose contr_ex G X)).Walk p2 q2}
    {w3 : ((Classical.choose contr_ex G X)).Walk p3 q3} (hn : (w1.edges ++ w2.edges ++ w3.edges).Nodup)
    {a1 b1 a2 b2 a3 b3 : V} {r1 : G.Walk a1 b1} {r2 : G.Walk a2 b2} {r3 : G.Walk a3 b3}
    {L1 L2 Lq3 : List (Sym2 V)}
    (e1 : (r1.edges.map ((fun e => (Classical.choose etr_ex X e)))).Perm (w1.edges.map Sum.inl ++ L1.map ((fun e => (Classical.choose etr_ex X e)))))
    (e2 : (r2.edges.map ((fun e => (Classical.choose etr_ex X e)))).Perm (w2.edges.map Sum.inl ++ L2.map ((fun e => (Classical.choose etr_ex X e)))))
    (e3 : (r3.edges.map ((fun e => (Classical.choose etr_ex X e)))).Perm (w3.edges.map Sum.inl ++ Lq3.map ((fun e => (Classical.choose etr_ex X e)))))
    (n1 : L1.Nodup) (n2 : L2.Nodup) (n3 : Lq3.Nodup) (o1 : ∀ e ∈ L1, ∀ v ∈ e, v ∉ X)
    (o2 : ∀ e ∈ L2, ∀ v ∈ e, v ∉ X) (o3 : ∀ e ∈ Lq3, ∀ v ∈ e, v ∉ X)
    (p1 : (∀ zZe ∈ L1, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ w1.edges)) (p2 : (∀ zZe ∈ L2, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ w2.edges)) (p3 : (∀ zZe ∈ Lq3, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ w3.edges)) :
    (r1.edges ++ r2.edges ++ r3.edges).Nodup := by
  classical
  have hn' := hn
  rw [nodup3_iff] at hn'
  obtain ⟨-, -, -, d12, d13, d23⟩ := hn'
  obtain ⟨B, hB, hBn⟩ := trace_outside_list (X := X) (L := L1 ++ L2 ++ Lq3) (by
      intro e he
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · exact o1 e he
      · exact o2 e he
      · exact o3 e he)
    (nodup3 n1 n2 n3 (PortsIn.disj D hRd p1 p2 d12) (PortsIn.disj D hRd p1 p3 d13) (PortsIn.disj D hRd p2 p3 d23))
  refine nodup_of_trace (A := w1.edges ++ w2.edges ++ w3.edges) (B := B) ?_ hn hBn
  simp only [List.map_append] at hB ⊢
  refine ((e1.append e2).append e3).trans ?_
  rw [← hB]
  exact perm9 _ _ _ _ _ _

end FanL
end Q36

namespace Q36
open SimpleGraph
section L5c2
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma L5_XXXY [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : ((((Classical.choose contr_ex G X)))).Walk zZa zZb) (zZQ : ((((Classical.choose contr_ex G X)))).Walk zZb zZc) (zZR : ((((Classical.choose contr_ex G X)))).Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)))) {a b c d : V}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∉ X)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (∃ (zZP : G.Walk a b) (zZQ : G.Walk b c) (zZR : G.Walk c d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)) := by
  classical
  obtain ⟨R, hR, hRd⟩ := fan_bdry (NT3.compl D) (x := d) hd
  have hL := hH (some ⟨a, ha⟩) (some ⟨b, hb⟩) (some ⟨c, hc⟩) none (by simpa using hab)
    (by simpa using hac) (by simpa using hbc) (by simp) (by simp)
  obtain ⟨P, Q, S, hP, hQ, hS, hn, -, -, -⟩ := (Link3.paths hL)
  obtain ⟨r1, L1, e1, n1, o1, p1, -⟩ := flift_ss hR hRd D P hP
  obtain ⟨r2, L2, e2, n2, o2, p2, -⟩ := flift_ss hR hRd D Q hQ
  obtain ⟨r3, Lq3, e3, n3, o3, p3, -⟩ := flift_sn hR S hS
  exact ⟨r1, r2, r3, assemble3 D hRd hn e1 e2 e3 n1 n2 n3 o1 o2 o3 p1 p2 p3, by simp, by simp,
    by simp⟩

lemma L5_XXYX [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : ((((Classical.choose contr_ex G X)))).Walk zZa zZb) (zZQ : ((((Classical.choose contr_ex G X)))).Walk zZb zZc) (zZR : ((((Classical.choose contr_ex G X)))).Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)))) {a b c d : V}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∉ X) (hd : d ∈ X)
    (hab : a ≠ b) (hbd : b ≠ d) : (∃ (zZP : G.Walk a b) (zZQ : G.Walk b c) (zZR : G.Walk c d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)) := by
  classical
  obtain ⟨R, hR, hRd⟩ := fan_bdry (NT3.compl D) (x := c) hc
  have hL := hH (some ⟨a, ha⟩) (some ⟨b, hb⟩) none (some ⟨d, hd⟩) (by simpa using hab)
    (by simp) (by simp) (by simpa using hbd) (by simp)
  obtain ⟨P, Q, S, hP, hQ, hS, hn, -, -, -⟩ := (Link3.paths hL)
  obtain ⟨r1, L1, e1, n1, o1, p1, -⟩ := flift_ss hR hRd D P hP
  obtain ⟨r2, L2, e2, n2, o2, p2, -⟩ := flift_sn hR Q hQ
  obtain ⟨r3, Lq3, e3, n3, o3, p3, -⟩ := flift_ns hR S hS
  exact ⟨r1, r2, r3, assemble3 D hRd hn e1 e2 e3 n1 n2 n3 o1 o2 o3 p1 p2 p3, by simp, by simp,
    by simp⟩

end L5c2
end Q36

namespace Q36
open SimpleGraph
section Sides
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma nodup_sides {LX LC LY : List (Sym2 V)} (hX : ∀ e ∈ LX, ∀ v ∈ e, v ∈ X)
    (hY : ∀ e ∈ LY, ∀ v ∈ e, v ∉ X) (hC : ∀ e ∈ LC, (∃ v ∈ e, v ∈ X) ∧ ∃ v ∈ e, v ∉ X)
    (nX : LX.Nodup) (nC : LC.Nodup) (nY : LY.Nodup) : (LX ++ LC ++ LY).Nodup := by
  refine nodup3 nX nC nY ?_ ?_ ?_
  · intro e he he'
    obtain ⟨-, v, hv, hvX⟩ := hC e he'
    exact hvX (hX e he v hv)
  · intro e he he'
    exact hY e he' _ (Sym2.out_fst_mem e) (hX e he _ (Sym2.out_fst_mem e))
  · intro e he he'
    obtain ⟨v, hv, hvX⟩ := (hC e he).1
    exact hY e he' v hv hvX

lemma edges_in_of_support {a b : V} (W : G.Walk a b) (h : ∀ v ∈ W.support, v ∈ X) :
    ∀ e ∈ W.edges, ∀ v ∈ e, v ∈ X :=
  fun _ he v hv => h v (W.mem_support_of_mem_edges he hv)

lemma cut_edge_sides {b c : V} (hb : b ∈ X) (hc : c ∉ X) :
    (∃ v ∈ s(b, c), v ∈ X) ∧ ∃ v ∈ s(b, c), v ∉ X :=
  ⟨⟨b, Sym2.mem_mk_left _ _, hb⟩, ⟨c, Sym2.mem_mk_right _ _, hc⟩⟩

lemma exists_port [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) : ∃ (β : X) (γ : V), γ ∉ X ∧ G.Adj β γ := by
  obtain ⟨hHc, -, -, -⟩ := (NT3.props D)
  obtain ⟨w1, w2, w3, d12, d13, d23, he⟩ := nbr_three hHc (none : Option X)
  have h := (he w1).2 (Or.inl rfl)
  cases w1 with
  | none => exact absurd h contr_adj_nn
  | some β => obtain ⟨γ, hγ, h⟩ := contr_adj_ns.mp h; exact ⟨β, γ, hγ, h⟩

lemma lift_in3 {s1 t1 s2 t2 s3 t3 : X} {A : Set (Option X)} (hA : none ∈ A)
    (hL : (∃ (zZP : (((Classical.choose contr_ex G X))).Walk ((some s1)) ((some t1))) (zZQ : (((Classical.choose contr_ex G X))).Walk ((some s2)) ((some t2))) (zZR : (((Classical.choose contr_ex G X))).Walk ((some s3)) ((some t3))), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (A : Set _))) :
    ∃ (r1 : G.Walk s1 t1) (r2 : G.Walk s2 t2) (r3 : G.Walk s3 t3),
      (r1.edges ++ r2.edges ++ r3.edges).Nodup ∧
      (∀ v ∈ r1.support, v ∈ X) ∧ (∀ v ∈ r2.support, v ∈ X) ∧ (∀ v ∈ r3.support, v ∈ X) := by
  obtain ⟨P, Q, R, hn, hPA, hQA, hRA⟩ := hL
  obtain ⟨r1, s1X, -, e1⟩ := liftH_in P (fun h => hPA _ h hA)
  obtain ⟨r2, s2X, -, e2⟩ := liftH_in Q (fun h => hQA _ h hA)
  obtain ⟨r3, s3X, -, e3⟩ := liftH_in R (fun h => hRA _ h hA)
  refine ⟨r1, r2, r3, ?_, s1X, s2X, s3X⟩
  apply List.Nodup.of_map ((fun e => (Classical.choose etr_ex X e)))
  rw [List.map_append, List.map_append, e1, e2, e3, ← List.map_append, ← List.map_append]
  exact hn.map Sum.inl_injective

lemma perm_xxyy {α : Type*} [DecidableEq α] (r1 r2 q1 q2 : List α) (c : α) :
    (r1 ++ (r2 ++ c :: q1) ++ q2).Perm ((r1 ++ r2) ++ [c] ++ (q1 ++ q2)) :=
  List.perm_iff_count.mpr (fun x => by
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega)

lemma L5_XXYY [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G X)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G X)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _)))) (hK : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _))))
    {a b c d : V} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∉ X) (hd : d ∉ X) (hcd : c ≠ d) :
    (∃ (zZP : G.Walk a b) (zZQ : G.Walk b c) (zZR : G.Walk c d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)) := by
  classical
  obtain ⟨β, γ, hγ, hβγ⟩ := exists_port D
  obtain ⟨r1, r2, hrn, r1X, r2X, -, -⟩ := lift_in2 (s1 := ⟨a, ha⟩) (t1 := ⟨b, hb⟩)
    (s2 := ⟨b, hb⟩) (t2 := β) (Set.mem_singleton _)
    (hH none _ _ _ _ (by simp) (by simp) (by simp) (by simp))
  obtain ⟨q1, q2, hqn, q1X, q2X, -, -⟩ := lift_in2 (X := Xᶜ) (s1 := ⟨γ, hγ⟩) (t1 := ⟨c, hc⟩)
    (s2 := ⟨c, hc⟩) (t2 := ⟨d, hd⟩) (Set.mem_singleton _)
    (hK none _ _ _ _ (by simp) (by simp) (by simp) (by simp))
  refine ⟨r1, r2.append (Walk.cons hβγ q1), q2, ?_, by simp, by simp, by simp⟩
  rw [Walk.edges_append, Walk.edges_cons]
  refine (perm_xxyy _ _ _ _ _).nodup_iff.mpr (nodup_sides (X := X) ?_ ?_ ?_ hrn
    (List.nodup_singleton _) hqn)
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact edges_in_of_support r1 r1X e he
    · exact edges_in_of_support r2 r2X e he
  · intro e he v hv
    rcases List.mem_append.mp he with he | he
    · simpa using edges_in_of_support (X := Xᶜ) q1 q1X e he v hv
    · simpa using edges_in_of_support (X := Xᶜ) q2 q2X e he v hv
  · intro e he
    rw [List.mem_singleton] at he; subst he
    exact cut_edge_sides β.2 hγ

end Sides
end Q36

namespace Q36
open SimpleGraph
section L5c3
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma nodup_inK {LX LK : List (Sym2 V)} {A : List (Sym2 (Option (Xᶜ : Set V)))}
    (hX : ∀ e ∈ LX, ∀ v ∈ e, v ∈ X) (nX : LX.Nodup) (hK : LK.map ((fun e => (Classical.choose etr_ex Xᶜ e))) = A.map Sum.inl)
    (nA : A.Nodup) : (LX ++ LK).Nodup := by
  have nK : LK.Nodup := by
    apply List.Nodup.of_map ((fun e => (Classical.choose etr_ex Xᶜ e))); rw [hK]; exact nA.map Sum.inl_injective
  rw [List.nodup_append]
  refine ⟨nX, nK, ?_⟩
  rintro e he e' he' rfl
  have h1 : (Classical.choose etr_ex Xᶜ e) = Sum.inr _ := etr_inr (fun v hv => by simpa using hX e he v hv)
  have h2 : (Classical.choose etr_ex Xᶜ e) ∈ A.map Sum.inl := hK ▸ List.mem_map_of_mem he'
  rw [h1] at h2
  simp at h2

lemma perm_xyyx {α : Type*} [DecidableEq α] (u1 r1 r2 r3 u2 : List α) :
    ((u1 ++ r1) ++ r2 ++ (r3 ++ u2)).Perm ((u1 ++ u2) ++ (r1 ++ r2 ++ r3)) :=
  List.perm_iff_count.mpr (fun x => by simp only [List.count_append]; omega)

lemma L5_XYYX [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G X)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G X)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _)))) (hK : (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZa zZb) (zZQ : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZb zZc) (zZR : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _))))
    {a b c d : V} (ha : a ∈ X) (hb : b ∉ X) (hc : c ∉ X) (hd : d ∈ X) (hbc : b ≠ c) :
    (∃ (zZP : G.Walk a b) (zZQ : G.Walk b c) (zZR : G.Walk c d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)) := by
  classical
  have hKc := (NT3.props (NT3.compl D)).1
  have hL := hK none (some ⟨b, hb⟩) (some ⟨c, hc⟩) none (by simp) (by simp)
    (by simpa using hbc) (by simp) (by simp)
  obtain ⟨P, Q, S, hP, hQ, hS, hn, -, -, -⟩ := (Link3.paths hL)
  obtain ⟨b1, c1, hc1, hbc1, hm1, r1, -, -, e1⟩ := liftH_into (X := Xᶜ) P hP
  obtain ⟨b3, c3, hc3, hbc3, hm3, r3, -, -, e3⟩ := liftH_out (X := Xᶜ) S hS
  have nQ : none ∉ Q.support := by
    intro hq
    obtain ⟨x1, x2, e12, a1, a2, m1, m2⟩ := thru_info Q hQ hq
    have hn' : (Q.edges ++ (P.edges ++ S.edges)).Nodup := by
      refine List.Perm.nodup_iff ?_ |>.mp hn
      exact List.perm_iff_count.mpr (fun x => by simp only [List.count_append]; omega)
    have d13 : some b1 ≠ some b3 := by
      intro h
      rw [nodup3_iff] at hn
      exact hn.2.2.2.2.1 _ hm1 (h ▸ hm3)
    exact two_thru hKc hn' a1 a2 (contr_adj_sn.mpr ⟨c1, hc1, hbc1⟩)
      (contr_adj_sn.mpr ⟨c3, hc3, hbc3⟩) e12 d13 m1 m2 (List.mem_append_left _ hm1)
      (List.mem_append_right _ hm3)
  obtain ⟨r2, -, -, e2⟩ := liftH_in Q nQ
  have hc1X : c1 ∈ X := by simpa using hc1
  have hc3X : c3 ∈ X := by simpa using hc3
  obtain ⟨u1, u2, hun, u1X, u2X, -, -⟩ := lift_in2 (s1 := ⟨a, ha⟩) (t1 := ⟨c1, hc1X⟩)
    (s2 := ⟨c3, hc3X⟩) (t2 := ⟨d, hd⟩) (Set.mem_singleton _)
    (hH none _ _ _ _ (by simp) (by simp) (by simp) (by simp))
  refine ⟨u1.append r1, r2, r3.append u2, ?_, by simp, by simp, by simp⟩
  simp only [Walk.edges_append]
  refine (perm_xyyx _ _ _ _ _).nodup_iff.mpr (nodup_inK (X := X) ?_ hun ?_ hn)
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact edges_in_of_support u1 u1X e he
    · exact edges_in_of_support u2 u2X e he
  · simp only [List.map_append, e1, e2, e3]

end L5c3
end Q36

namespace Q36
open SimpleGraph
section L4def
variable {V : Type*} {G : SimpleGraph V}



lemma Link3.flip12 {A : Set V} {s t b x y : V} (h : (∃ (zZP : G.Walk s b) (zZQ : G.Walk b t) (zZR : G.Walk x y), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (A : Set _))) :
    (∃ (zZP : G.Walk t b) (zZQ : G.Walk b s) (zZR : G.Walk x y), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (A : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (A : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (A : Set _)) := by
  obtain ⟨P, Q, R, hn, h1, h2, h3⟩ := h
  refine ⟨Q.reverse, P.reverse, R, ?_, by simpa using h2, by simpa using h1, h3⟩
  rw [nodup3_iff] at hn ⊢
  obtain ⟨n1, n2, n3, d12, d13, d23⟩ := hn
  simp only [Walk.edges_reverse, List.nodup_reverse, List.mem_reverse]
  exact ⟨n2, n1, n3, fun e h h' => d12 e h' h, d23, d13⟩

lemma Good.pick [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) {u b d w z : V} (hw : G.Adj u w)
    (h : (∃ zZ1 zZ2, G.Adj u zZ1 ∧ G.Adj u zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ w ∧ zZ2 ≠ w ∧ (∃ (zZP : G.Walk zZ1 b) (zZQ : G.Walk b zZ2) (zZR : G.Walk w d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({u}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({u}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({u}) : Set _)))) (hz : G.Adj u z) (hzw : z ≠ w) :
    ∃ w2, G.Adj u w2 ∧ w2 ≠ w ∧ w2 ≠ z ∧ (∃ (zZP : G.Walk z b) (zZQ : G.Walk b w2) (zZR : G.Walk w d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({u}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({u}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({u}) : Set _)) := by
  obtain ⟨w1, w2, a1, a2, d12, d1, d2, L⟩ := h
  by_cases e1 : z = w1
  · subst e1; exact ⟨w2, a2, d2, Ne.symm d12, L⟩
  by_cases e2 : z = w2
  · subst e2; exact ⟨w1, a1, d1, d12, (Link3.flip12 L)⟩
  exact (four_nbrs hG a1.symm a2.symm hw.symm hz.symm d12 d1 (Ne.symm e1) d2 (Ne.symm e2)
    (Ne.symm hzw)).elim

end L4def
end Q36

namespace Q36
open SimpleGraph
section L5c4
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma perm_xyxy {α : Type*} [DecidableEq α] (h1 h2 h3 k1 k2 k3 : List α) (c1 c2 c3 : α) :
    ((h3 ++ c1 :: k1) ++ (k2 ++ c2 :: h1) ++ (h2 ++ c3 :: k3)).Perm
      ((h1 ++ h2 ++ h3) ++ [c1, c2, c3] ++ (k1 ++ k2 ++ k3)) :=
  List.perm_iff_count.mpr (fun x => by
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega)

lemma none_port {W : Set V} {z : Option W} (h : ((Classical.choose contr_ex G W)).Adj none z) :
    ∃ (β : W) (γ : V), z = some β ∧ γ ∉ W ∧ G.Adj β γ := by
  cases z with
  | none => exact absurd h contr_adj_nn
  | some β => obtain ⟨γ, hγ, h⟩ := contr_adj_ns.mp h; exact ⟨β, γ, rfl, hγ, h⟩

lemma L5_XYXY [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G X))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G X))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G X)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G X)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G X))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G X))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G X))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _))))) (hK : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G Xᶜ))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G Xᶜ))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G Xᶜ)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G Xᶜ)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _)))))
    {a b c d : V} (ha : a ∈ X) (hb : b ∉ X) (hc : c ∈ X) (hd : d ∉ X) :
    (∃ (zZP : G.Walk a b) (zZQ : G.Walk b c) (zZR : G.Walk c d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)) := by
  classical
  have hHc := (NT3.props D).1
  have hKc := (NT3.props (NT3.compl D)).1
  obtain ⟨β0, γ0, hγ0, a0⟩ := exists_port D
  obtain ⟨w', aw', -, gH⟩ := hH none (some ⟨c, hc⟩) (some ⟨a, ha⟩) (by simp) (by simp)
    (some β0) (contr_adj_ns.mpr ⟨γ0, hγ0, a0⟩)
  obtain ⟨β', γ', rfl, hγ', a'⟩ := none_port aw'
  have aK' : ((Classical.choose contr_ex G Xᶜ)).Adj none (some ⟨γ', hγ'⟩) :=
    contr_adj_ns.mpr ⟨β', by simpa using β'.2, a'.symm⟩
  obtain ⟨y', ay', ny', gK⟩ := hK none (some ⟨b, hb⟩) (some ⟨d, hd⟩) (by simp) (by simp) _ aK'
  obtain ⟨y'', δ'', rfl, hδ'', a''⟩ := none_port ay'
  obtain ⟨wy2, ay2, ny2, ny2', LK⟩ := Good.pick hKc ay' gK aK' (Ne.symm ny')
  obtain ⟨y2, δ2, rfl, hδ2, a2⟩ := none_port ay2
  have hδ2X : δ2 ∈ X := by simpa using hδ2
  have nδ : δ2 ≠ β' := by
    intro h
    apply ny2'
    congr 1; exact Subtype.ext ((NT3.uniq D) β' β'.2 _ _ y2.2 hγ' (by rw [← h]; exact a2.symm) a')
  obtain ⟨wb2, ab2, nb2, nb2', LH⟩ := Good.pick hHc aw' gH (z := some ⟨δ2, hδ2X⟩)
    (contr_adj_ns.mpr ⟨y2, y2.2, a2.symm⟩)
    (fun h => nδ (by simp only [Option.some.injEq] at h; rw [← h]))
  obtain ⟨β2, ζ, rfl, hζ, aζ⟩ := none_port ab2
  have nβ2 : β2 ≠ β' := fun h => nb2 (by rw [h])
  have nβ2' : (β2 : V) ≠ δ2 := fun h => nb2' (by congr 1; exact Subtype.ext h)

  have hζy : ζ = y'' := by
    have aζK : ((Classical.choose contr_ex G Xᶜ)).Adj none (some ⟨ζ, hζ⟩) :=
      contr_adj_ns.mpr ⟨β2, by simpa using β2.2, aζ.symm⟩
    by_contra hne
    have e1 : (some ⟨ζ, hζ⟩ : Option (Xᶜ : Set V)) ≠ some ⟨γ', hγ'⟩ := by
      intro h
      simp only [Option.some.injEq, Subtype.mk.injEq] at h
      subst h
      exact nβ2 (Subtype.ext ((NT3.uniq (NT3.compl D)) ζ hζ _ _ (by simpa using β2.2) (by simpa using β'.2)
        aζ.symm a'.symm))
    have e2 : (some ⟨ζ, hζ⟩ : Option (Xᶜ : Set V)) ≠ some y2 := by
      intro h
      simp only [Option.some.injEq] at h
      subst h
      exact nβ2' ((NT3.uniq (NT3.compl D)) ζ hζ _ _ (by simpa using β2.2) (by simpa using hδ2X)
        aζ.symm a2)
    have e3 : (some ⟨ζ, hζ⟩ : Option (Xᶜ : Set V)) ≠ some y'' := by
      intro h; simp only [Option.some.injEq] at h; exact hne (congrArg Subtype.val h)
    exact four_nbrs hKc aK'.symm ay2.symm ay'.symm aζK.symm (Ne.symm ny2') (Ne.symm ny')
      (Ne.symm e1) ny2 (Ne.symm e2) (Ne.symm e3)
  subst hζy
  obtain ⟨h1, h2, h3, hhn, h1X, h2X, h3X⟩ := lift_in3 (Set.mem_singleton _) LH
  obtain ⟨k1, k2, k3, hkn, k1X, k2X, k3X⟩ := lift_in3 (X := Xᶜ) (Set.mem_singleton _) LK
  refine ⟨h3.reverse.append (Walk.cons a' k1), k2.append (Walk.cons a2 h1),
    h2.append (Walk.cons aζ k3), ?_, by simp, by simp, by simp⟩
  simp only [Walk.edges_append, Walk.edges_cons, Walk.edges_reverse]
  refine (perm_xyxy _ _ _ _ _ _ _ _ _).nodup_iff.mpr (nodup_sides (X := X) ?_ ?_ ?_ ?_ ?_ hkn)
  · intro e he
    simp only [List.mem_append, List.mem_reverse] at he
    rcases he with (he | he) | he
    · exact edges_in_of_support h1 h1X e he
    · exact edges_in_of_support h2 h2X e he
    · exact edges_in_of_support h3 h3X e he
  · intro e he v hv
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · simpa using edges_in_of_support (X := Xᶜ) k1 k1X e he v hv
    · simpa using edges_in_of_support (X := Xᶜ) k2 k2X e he v hv
    · simpa using edges_in_of_support (X := Xᶜ) k3 k3X e he v hv
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact cut_edge_sides β'.2 hγ'
    · obtain ⟨h, h'⟩ := cut_edge_sides (X := X) hδ2X y2.2
      exact ⟨by simpa [Sym2.eq_swap] using h, by simpa [Sym2.eq_swap] using h'⟩
    · exact cut_edge_sides β2.2 hζ
  · have hn := hhn
    rw [nodup3_iff] at hn ⊢
    obtain ⟨n1, n2, n3, d12, d13, d23⟩ := hn
    simp only [List.nodup_reverse, List.mem_reverse]
    exact ⟨n1, n2, n3, d12, d13, d23⟩
  · have x1 : (β' : V) ∈ X := β'.2
    have x2 : (β2 : V) ∈ X := β2.2
    have y1 : (y2 : V) ∉ X := y2.2
    have ne1 : (y2 : V) ≠ γ' := fun h => ny2' (by congr 1; exact Subtype.ext h)
    have ne2 : (y2 : V) ≠ y'' := fun h => ny2 (by congr 1; exact Subtype.ext h)
    have ne3 : (β2 : V) ≠ β' := fun h => nβ2 (Subtype.ext h)
    have q12 : s((β' : V), γ') ≠ s((y2 : V), δ2) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact y1 (by rw [← h1]; exact x1)
      · exact nδ h1.symm
    have q13 : s((β' : V), γ') ≠ s((β2 : V), (y'' : V)) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact ne3 h1.symm
      · exact hζ (by rw [← h1]; exact x1)
    have q23 : s((y2 : V), δ2) ≠ s((β2 : V), (y'' : V)) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact y1 (by rw [h1]; exact x2)
      · exact ne2 h1
    simp [q12, q13, q23]

end L5c4
end Q36

namespace Q36
open SimpleGraph
section L5step
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma L5_stepX [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH5 : (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : ((((Classical.choose contr_ex G X)))).Walk zZa zZb) (zZQ : ((((Classical.choose contr_ex G X)))).Walk zZb zZc) (zZR : ((((Classical.choose contr_ex G X)))).Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)))) (hK5 : (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZa zZb) (zZQ : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZb zZc) (zZR : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _))))
    (hH3 : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G X)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G X)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _)))) (hK3 : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _)))) (hH4 : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G X))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G X))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G X)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G X)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G X))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G X))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G X))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _)))))
    (hK4 : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G Xᶜ))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G Xᶜ))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G Xᶜ)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G Xᶜ)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _))))) {a b c d : V} (ha : a ∈ X)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (∃ (zZP : G.Walk a b) (zZQ : G.Walk b c) (zZR : G.Walk c d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)) := by
  by_cases hb : b ∈ X <;> by_cases hc : c ∈ X <;> by_cases hd : d ∈ X
  · exact L5_XXXX D hH5 ha hb hc hd hab hac hbc hbd hcd
  · exact L5_XXXY D hH5 ha hb hc hd hab hac hbc
  · exact L5_XXYX D hH5 ha hb hc hd hab hbd
  · exact L5_XXYY D hH3 hK3 ha hb hc hd hcd
  · exact (Link3.rev (L5_XXYX D hH5 hd hc hb ha (Ne.symm hcd) (Ne.symm hac)))
  · exact L5_XYXY D hH4 hK4 ha hb hc hd
  · exact L5_XYYX D hH3 hK5 ha hb hc hd hbc
  · exact Link3.rev (L5_XXXY (NT3.compl D) hK5 (by simpa using hd) (by simpa using hc) (by simpa using hb)
      (by simpa using ha) (Ne.symm hcd) (Ne.symm hbd) (Ne.symm hbc))

lemma L5_of_cut [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH5 : (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : ((((Classical.choose contr_ex G X)))).Walk zZa zZb) (zZQ : ((((Classical.choose contr_ex G X)))).Walk zZb zZc) (zZR : ((((Classical.choose contr_ex G X)))).Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)))) (hK5 : (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZa zZb) (zZQ : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZb zZc) (zZR : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _))))
    (hK5' : (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : ((((Classical.choose contr_ex G Xᶜᶜ)))).Walk zZa zZb) (zZQ : ((((Classical.choose contr_ex G Xᶜᶜ)))).Walk zZb zZc) (zZR : ((((Classical.choose contr_ex G Xᶜᶜ)))).Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _)))) (hH3 : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G X)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G X)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _)))) (hK3 : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G Xᶜ)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _))))
    (hK3' : (∀ zZa zZ1 zZ2 zZ3 zZ4, zZ1 ≠ zZa → zZ2 ≠ zZa → zZ3 ≠ zZa → zZ4 ≠ zZa → (∃ (zZP : ((((Classical.choose contr_ex G Xᶜᶜ)))).Walk zZ1 zZ2) (zZQ : ((((Classical.choose contr_ex G Xᶜᶜ)))).Walk zZ3 zZ4), (zZP.edges ++ zZQ.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZa}) : Set _)) ∧ ∀ zZv ∈ zZQ.support, zZv ∉ (({zZa}) : Set _)))) (hH4 : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G X))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G X))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G X)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G X)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G X))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G X))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G X))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _))))) (hK4 : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G Xᶜ))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G Xᶜ))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G Xᶜ)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G Xᶜ)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _)))))
    (hK4' : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G Xᶜᶜ))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G Xᶜᶜ))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G Xᶜᶜ)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G Xᶜᶜ)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G Xᶜᶜ))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G Xᶜᶜ))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G Xᶜᶜ))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _))))) : (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : G.Walk zZa zZb) (zZQ : G.Walk zZb zZc) (zZR : G.Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _))) := by
  intro a b c d hab hac hbc hbd hcd
  by_cases ha : a ∈ X
  · exact L5_stepX D hH5 hK5 hH3 hK3 hH4 hK4 ha hab hac hbc hbd hcd
  · exact L5_stepX (NT3.compl D) hK5 hK5' hK3 hK3' hK4 hK4' ha hab hac hbc hbd hcd

end L5step
section L5step2

theorem L5_cubic_of_L4 (hL4 : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj], (∀ zZv, (H.neighborSet zZv).ncard = 3) → H.IsEdgeConnected 3 → (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, H.Adj zZu zZw → ∃ zZw2, H.Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, H.Adj zZu zZ1 ∧ H.Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : H.Walk zZ1 zZb) (zZQ : H.Walk zZb zZ2) (zZR : H.Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _)))))
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) (hc : G.IsEdgeConnected 3) : (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : G.Walk zZa zZb) (zZQ : G.Walk zZb zZc) (zZR : G.Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _))) := by
  refine L5_all ?_ _ V G rfl hG hc
  intro V _ _ G _ X D hH hK hK'
  classical
  obtain ⟨hHc, hHe, hKc, hKe⟩ := (NT3.props D)
  obtain ⟨-, -, hKc', hKe'⟩ := (NT3.props (NT3.compl D))
  exact L5_of_cut D hH hK hK' (L3_cubic _ _ hHc hHe) (L3_cubic _ _ hKc hKe)
    (L3_cubic _ _ hKc' hKe') (hL4 _ _ hHc hHe) (hL4 _ _ hKc hKe) (hL4 _ _ hKc' hKe')

end L5step2
end Q36

namespace Q36
open SimpleGraph
section FanL2
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma contr_adj_some_collapse {u : X} {w : V} (h : G.Adj u w) :
    ((Classical.choose contr_ex G X)).Adj (some u) ((@dite (Option X) (w ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨w, zZh⟩) (fun _ => none))) := by
  by_cases hw : w ∈ X
  · rw [collapse_of_mem hw]; exact contr_adj.mpr h
  · rw [collapse_of_not_mem hw]; exact (contr_adj.mpr ⟨w, hw, h⟩)

variable {y : V} {R : ∀ γ, γ ∈ {zZx | zZx ∈ (Xᶜ : Set _) ∧ ∃ zZy, zZy ∉ (Xᶜ : Set _) ∧ G.Adj zZx zZy} → G.Walk y γ}
  (hR : ∀ γ hγ, (R γ hγ).IsPath ∧ ∀ v ∈ (R γ hγ).support, v ∈ Xᶜ)
  (hRd : ∀ β hβ β' hβ', β ≠ β' → ∀ e ∈ (R β hβ).edges, e ∉ (R β' hβ').edges)
include hR hRd

lemma flift_port [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hy : y ∉ X) {u : X} {zK : Option X}
    (hz : ((Classical.choose contr_ex G X)).Adj (some u) zK) (hyu : ((Classical.choose contr_ex G X)).Adj (some u) none → G.Adj u y)
    {t : X} (w : ((Classical.choose contr_ex G X)).Walk zK (some t)) (hw : w.IsPath) :
    ∃ z' : V, G.Adj u z' ∧ (@dite (Option X) (z' ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨z', zZh⟩) (fun _ => none)) = zK ∧ ∃ (r : G.Walk z' t) (L : List (Sym2 V)),
      (r.edges.map ((fun e => (Classical.choose etr_ex X e)))).Perm (w.edges.map Sum.inl ++ L.map ((fun e => (Classical.choose etr_ex X e)))) ∧ L.Nodup ∧
      (∀ e ∈ L, ∀ v ∈ e, v ∉ X) ∧ (∀ zZe ∈ L, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ w.edges) ∧
      ∀ v ∈ r.support, (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) ∈ w.support ∨ v ∉ X := by
  cases zK with
  | none =>
    obtain ⟨r, L, e, n, o, p, q⟩ := flift_ns hR w hw
    exact ⟨y, hyu hz, collapse_of_not_mem hy, r, L, e, n, o, p, q⟩
  | some z =>
    obtain ⟨r, L, e, n, o, p, q⟩ := flift_ss hR hRd D w hw
    exact ⟨z, (contr_adj.mp hz), collapse_of_mem z.2, r, L, e, n, o, p, q⟩

lemma flift_port_rev [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hy : y ∉ X) {u : X} {zK : Option X}
    (hz : ((Classical.choose contr_ex G X)).Adj (some u) zK) (hyu : ((Classical.choose contr_ex G X)).Adj (some u) none → G.Adj u y)
    {t : X} (w : ((Classical.choose contr_ex G X)).Walk (some t) zK) (hw : w.IsPath) :
    ∃ z' : V, G.Adj u z' ∧ (@dite (Option X) (z' ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨z', zZh⟩) (fun _ => none)) = zK ∧ ∃ (r : G.Walk t z') (L : List (Sym2 V)),
      (r.edges.map ((fun e => (Classical.choose etr_ex X e)))).Perm (w.edges.map Sum.inl ++ L.map ((fun e => (Classical.choose etr_ex X e)))) ∧ L.Nodup ∧
      (∀ e ∈ L, ∀ v ∈ e, v ∉ X) ∧ (∀ zZe ∈ L, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ w.edges) ∧
      ∀ v ∈ r.support, (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) ∈ w.support ∨ v ∉ X := by
  obtain ⟨z', hz', hc, r, L, e, n, o, p, q⟩ := flift_port hR hRd D hy hz hyu w.reverse hw.reverse
  refine ⟨z', hz', hc, r.reverse, L, ?_, n, o, fun e he => ?_, fun v hv => ?_⟩
  · rw [Walk.edges_reverse, List.map_reverse]
    refine (List.reverse_perm _).trans (e.trans ?_)
    rw [Walk.edges_reverse, List.map_reverse]
    exact (List.reverse_perm _).append_right _
  · obtain ⟨γ, hγ, h1, β, h2, h3⟩ := p e he
    exact ⟨γ, hγ, h1, β, h2, by simpa using h3⟩
  · rw [Walk.support_reverse, List.mem_reverse] at hv
    simpa using q v hv

end FanL2
end Q36

namespace Q36
open SimpleGraph
section L4A
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma avoid_u {u : V} (hu : u ∈ X) {p q : Option X} {w : ((Classical.choose contr_ex G X)).Walk p q}
    (hw : ∀ v ∈ w.support, v ∉ ({some ⟨u, hu⟩} : Set (Option X))) {a b : V} {r : G.Walk a b}
    (hr : ∀ v ∈ r.support, (@dite (Option X) (v ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨v, zZh⟩) (fun _ => none)) ∈ w.support ∨ v ∉ X) :
    ∀ v ∈ r.support, v ∉ ({u} : Set V) := by
  intro v hv hvu
  rw [Set.mem_singleton_iff] at hvu
  subst hvu
  rcases hr v hv with h | h
  · exact hw _ h (by rw [collapse_of_mem hu]; rfl)
  · exact h hu

lemma L4_A [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G X))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G X))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G X)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G X)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G X))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G X))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G X))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _))))) {u b d : V} (hu : u ∈ X)
    (hb : b ∈ X) (hd : d ∈ X) (hbu : b ≠ u) (hdu : d ≠ u) {w : V} (hw : G.Adj u w) :
    ∃ w', G.Adj u w' ∧ w' ≠ w ∧ (∃ zZ1 zZ2, G.Adj u zZ1 ∧ G.Adj u zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ w' ∧ zZ2 ≠ w' ∧ (∃ (zZP : G.Walk zZ1 b) (zZQ : G.Walk b zZ2) (zZR : G.Walk w' d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({u}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({u}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({u}) : Set _))) := by
  classical
  obtain ⟨y, hy, hyu⟩ : ∃ y, y ∉ X ∧
      (((Classical.choose contr_ex G X)).Adj (some ⟨u, hu⟩) none → G.Adj u y) := by
    by_cases hex : ∃ y, y ∉ X ∧ G.Adj u y
    · obtain ⟨y, hy, h⟩ := hex; exact ⟨y, hy, fun _ => h⟩
    · obtain ⟨c, -, hc, -, -⟩ := D.2.2.2.2
      exact ⟨c, hc, fun h => absurd (contr_adj_sn.mp h) hex⟩
  obtain ⟨R, hR, hRd⟩ := fan_bdry (NT3.compl D) (x := y) hy
  obtain ⟨wK, aw, nw, g⟩ := hH (some ⟨u, hu⟩) (some ⟨b, hb⟩) (some ⟨d, hd⟩)
    (by simpa using hbu) (by simpa using hdu) ((@dite (Option X) (w ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨w, zZh⟩) (fun _ => none))) (contr_adj_some_collapse hw)
  obtain ⟨w1, w2, a1, a2, d12, d1, d2, L⟩ := g
  obtain ⟨P, Q, S, hP, hQ, hS, hn, hPA, hQA, hSA⟩ := (Link3.paths L)
  obtain ⟨z1, b1, c1, r1, L1, e1, n1, o1, p1, s1⟩ := flift_port hR hRd D hy a1 hyu P hP
  obtain ⟨z2, b2, c2, r2, L2, e2, n2, o2, p2, s2⟩ := flift_port_rev hR hRd D hy a2 hyu Q hQ
  obtain ⟨z3, b3, c3, r3, Lq3, e3, n3, o3, p3, s3⟩ := flift_port hR hRd D hy aw hyu S hS
  refine ⟨z3, b3, fun h => nw (by rw [← c3, h]), z1, z2, b1, b2,
    fun h => d12 (by rw [← c1, ← c2, h]), fun h => d1 (by rw [← c1, ← c3, h]),
    fun h => d2 (by rw [← c2, ← c3, h]), r1, r2, r3,
    assemble3 D hRd hn e1 e2 e3 n1 n2 n3 o1 o2 o3 p1 p2 p3, avoid_u hu hPA s1,
    avoid_u hu hQA s2, avoid_u hu hSA s3⟩

end L4A
end Q36

namespace Q36
open SimpleGraph
section FanL3
variable {V : Type*} {G : SimpleGraph V} {X : Set V}


variable {y : V} {R : ∀ γ, γ ∈ {zZx | zZx ∈ (Xᶜ : Set _) ∧ ∃ zZy, zZy ∉ (Xᶜ : Set _) ∧ G.Adj zZx zZy} → G.Walk y γ}

lemma PortsL.disj [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd))
    (hRd : ∀ β hβ β' hβ', β ≠ β' → ∀ e ∈ (R β hβ).edges, e ∉ (R β' hβ').edges)
    {A A' : List (Sym2 (Option X))} {L L' : List (Sym2 V)} (h : (∀ zZe ∈ L, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ A))
    (h' : (∀ zZe ∈ L', ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ A')) (hd : ∀ e ∈ A, e ∉ A') : ∀ e ∈ L, e ∉ L' := by
  intro e he he'
  obtain ⟨γ, hγ, e1, β, a1, m1⟩ := h e he
  obtain ⟨γ', hγ', e2, β', a2, m2⟩ := h' e he'
  by_cases hg : γ = γ'
  · subst hg
    have := partner_eq D a1 a2 hγ.1
    subst this
    exact hd _ m1 m2
  · exact hRd γ hγ γ' hγ' hg e e1 e2

lemma assemble3L [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd))
    (hRd : ∀ β hβ β' hβ', β ≠ β' → ∀ e ∈ (R β hβ).edges, e ∉ (R β' hβ').edges)
    {A1 A2 A3 : List (Sym2 (Option X))} (hn : (A1 ++ A2 ++ A3).Nodup)
    {a1 b1 a2 b2 a3 b3 : V} {r1 : G.Walk a1 b1} {r2 : G.Walk a2 b2} {r3 : G.Walk a3 b3}
    {L1 L2 Lq3 : List (Sym2 V)}
    (e1 : (r1.edges.map ((fun e => (Classical.choose etr_ex X e)))).Subperm (A1.map Sum.inl ++ L1.map ((fun e => (Classical.choose etr_ex X e)))))
    (e2 : (r2.edges.map ((fun e => (Classical.choose etr_ex X e)))).Subperm (A2.map Sum.inl ++ L2.map ((fun e => (Classical.choose etr_ex X e)))))
    (e3 : (r3.edges.map ((fun e => (Classical.choose etr_ex X e)))).Subperm (A3.map Sum.inl ++ Lq3.map ((fun e => (Classical.choose etr_ex X e)))))
    (n1 : L1.Nodup) (n2 : L2.Nodup) (n3 : Lq3.Nodup) (o1 : ∀ e ∈ L1, ∀ v ∈ e, v ∉ X)
    (o2 : ∀ e ∈ L2, ∀ v ∈ e, v ∉ X) (o3 : ∀ e ∈ Lq3, ∀ v ∈ e, v ∉ X)
    (p1 : (∀ zZe ∈ L1, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ A1)) (p2 : (∀ zZe ∈ L2, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ A2)) (p3 : (∀ zZe ∈ Lq3, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ A3)) :
    (r1.edges ++ r2.edges ++ r3.edges).Nodup := by
  classical
  have hn' := hn
  rw [nodup3_iff] at hn'
  obtain ⟨-, -, -, d12, d13, d23⟩ := hn'
  obtain ⟨B, hB, hBn⟩ := trace_outside_list (X := X) (L := L1 ++ L2 ++ Lq3) (by
      intro e he
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · exact o1 e he
      · exact o2 e he
      · exact o3 e he)
    (nodup3 n1 n2 n3 (PortsL.disj D hRd p1 p2 d12) (PortsL.disj D hRd p1 p3 d13) (PortsL.disj D hRd p2 p3 d23))
  apply List.Nodup.of_map ((fun e => (Classical.choose etr_ex X e)))
  have big : ((A1 ++ A2 ++ A3).map Sum.inl ++ B.map Sum.inr).Nodup := by
    rw [List.nodup_append]
    refine ⟨hn.map Sum.inl_injective, hBn.map Sum.inr_injective, ?_⟩
    intro x hx z hz hxz
    simp only [List.mem_map] at hx hz
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hz
    simp at hxz
  have sp : (List.map ((fun e => (Classical.choose etr_ex X e))) (r1.edges ++ r2.edges ++ r3.edges)).Subperm
      ((A1 ++ A2 ++ A3).map Sum.inl ++ B.map Sum.inr) := by
    simp only [List.map_append] at hB ⊢
    refine ((e1.append e2).append e3).trans ?_
    rw [← hB]
    exact (perm9 _ _ _ _ _ _).subperm
  obtain ⟨l, hp, hs⟩ := sp
  exact hp.nodup_iff.mp (big.sublist hs)

end FanL3
end Q36

namespace Q36
open SimpleGraph
section PortL
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma nodupA {α : Type*} [DecidableEq α] {e : α} {W1 W2 W3 A1 A2 A3 : List α}
    {P1 P2 P3 : Prop} (hW : (W1 ++ W2 ++ W3).Nodup) (h1 : e ∉ W1) (h2 : e ∉ W2) (h3 : e ∉ W3)
    (c1 : A1.Perm W1 ∨ (P1 ∧ A1.Perm (e :: W1))) (c2 : A2.Perm W2 ∨ (P2 ∧ A2.Perm (e :: W2)))
    (c3 : A3.Perm W3 ∨ (P3 ∧ A3.Perm (e :: W3))) (x12 : ¬ (P1 ∧ P2)) (x13 : ¬ (P1 ∧ P3))
    (x23 : ¬ (P2 ∧ P3)) : (A1 ++ A2 ++ A3).Nodup := by
  rw [List.nodup_iff_count_le_one] at hW ⊢
  intro a
  have hw := hW a
  simp only [List.count_append] at hw ⊢
  have z1 : W1.count e = 0 := List.count_eq_zero.mpr h1
  have z2 : W2.count e = 0 := List.count_eq_zero.mpr h2
  have z3 : W3.count e = 0 := List.count_eq_zero.mpr h3
  rcases c1 with c1 | ⟨q1, c1⟩ <;> rcases c2 with c2 | ⟨q2, c2⟩ <;>
    rcases c3 with c3 | ⟨q3, c3⟩ <;>
    simp only [c1.count_eq, c2.count_eq, c3.count_eq, List.count_cons] <;>
    by_cases ha : e = a <;> simp_all

lemma perm_lc {α : Type*} [DecidableEq α] (a b c : List α) :
    (a ++ (b ++ c)).Perm (b ++ (a ++ c)) :=
  List.perm_iff_count.mpr (fun x => by simp only [List.count_append]; omega)

variable {y : V} {R : ∀ γ, γ ∈ {zZx | zZx ∈ (Xᶜ : Set _) ∧ ∃ zZy, zZy ∉ (Xᶜ : Set _) ∧ G.Adj zZx zZy} → G.Walk y γ}
  (hR : ∀ γ hγ, (R γ hγ).IsPath ∧ ∀ v ∈ (R γ hγ).support, v ∈ Xᶜ)
  (hRd : ∀ β hβ β' hβ', β ≠ β' → ∀ e ∈ (R β hβ).edges, e ∉ (R β' hβ').edges)
include hR hRd

lemma portA [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) {u : X} {yu : V} (hyu : yu ∉ X)
    (hyuA : ((Classical.choose contr_ex G X)).Adj (some u) none → G.Adj u yu) {zK : Option X}
    (hz : ((Classical.choose contr_ex G X)).Adj (some u) zK) (W : ((Classical.choose contr_ex G X)).Walk zK none) (hW : W.IsPath)
    (hWA : ∀ v ∈ W.support, v ∉ ({some u} : Set (Option X))) :
    ∃ z' : V, G.Adj u z' ∧ (@dite (Option X) (z' ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨z', zZh⟩) (fun _ => none)) = zK ∧ ∃ (r : G.Walk z' y) (L : List (Sym2 V))
      (A : List (Sym2 (Option X))),
      (r.edges.map ((fun e => (Classical.choose etr_ex X e)))).Subperm (A.map Sum.inl ++ L.map ((fun e => (Classical.choose etr_ex X e)))) ∧ L.Nodup ∧
      (∀ e ∈ L, ∀ v ∈ e, v ∉ X) ∧ (∀ zZe ∈ L, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ A) ∧
      (A.Perm W.edges ∨ (zK = none ∧ A.Perm (s(some u, none) :: W.edges))) ∧
      ∀ v ∈ r.support, v ≠ u := by
  cases zK with
  | none =>
    have hWn : W = Walk.nil := Walk.isPath_iff_eq_nil.mp hW
    subst hWn
    have hua := hyuA hz
    have g := bdry_of_adj hua hyu
    refine ⟨yu, hua, collapse_of_not_mem hyu, (R yu g).reverse, (R yu g).edges.reverse,
      [s(some u, none)], ?_, List.nodup_reverse.mpr (hR yu g).1.isTrail.edges_nodup, ?_, ?_,
      Or.inr ⟨rfl, by simp⟩, ?_⟩
    · rw [Walk.edges_reverse]
      exact (List.sublist_append_right _ _).subperm
    · intro e he; exact fan_out_edges hR yu g e (List.mem_reverse.mp he)
    · intro e he; exact ⟨yu, g, List.mem_reverse.mp he, u, hua, by simp⟩
    · intro v hv h
      rw [Walk.support_reverse, List.mem_reverse] at hv
      exact (hR yu g).2 v hv (h ▸ u.2)
  | some z =>
    obtain ⟨r, L, e, n, o, p, q⟩ := flift_sn hR W hW
    exact ⟨z, (contr_adj.mp hz), collapse_of_mem z.2, r, L, W.edges, e.subperm, n, o, p, Or.inl (List.Perm.refl _),
      fun v hv h => avoid_u u.2 hWA q v hv (by rw [h]; rfl)⟩

lemma portB [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) {u : X} {yu : V} (hyu : yu ∉ X)
    (hyuA : ((Classical.choose contr_ex G X)).Adj (some u) none → G.Adj u yu) {zK : Option X}
    (hz : ((Classical.choose contr_ex G X)).Adj (some u) zK) {t : X} (W : ((Classical.choose contr_ex G X)).Walk zK (some t))
    (hW : W.IsPath) (hWA : ∀ v ∈ W.support, v ∉ ({some u} : Set (Option X))) :
    ∃ z' : V, G.Adj u z' ∧ (@dite (Option X) (z' ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨z', zZh⟩) (fun _ => none)) = zK ∧ ∃ (r : G.Walk z' t) (L : List (Sym2 V))
      (A : List (Sym2 (Option X))),
      (r.edges.map ((fun e => (Classical.choose etr_ex X e)))).Subperm (A.map Sum.inl ++ L.map ((fun e => (Classical.choose etr_ex X e)))) ∧ L.Nodup ∧
      (∀ e ∈ L, ∀ v ∈ e, v ∉ X) ∧ (∀ zZe ∈ L, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ A) ∧
      (A.Perm W.edges ∨ (zK = none ∧ A.Perm (s(some u, none) :: W.edges))) ∧
      ∀ v ∈ r.support, v ≠ u := by
  classical
  cases zK with
  | none =>
    have hua := hyuA hz
    have g := bdry_of_adj hua hyu
    obtain ⟨r', L', e', n', o', p', q'⟩ := flift_ns hR W hW
    have dis : ∀ e ∈ (R yu g).edges, e ∉ L' := by
      intro e he he'
      obtain ⟨γ, hγ, h1, β, h2, h3⟩ := p' e he'
      by_cases hg : yu = γ
      · subst hg
        have hβ := partner_eq D hua h2 hyu
        subst hβ
        exact hWA _ (W.fst_mem_support_of_mem_edges h3) rfl
      · exact hRd yu g γ hγ hg e he h1
    refine ⟨yu, hua, collapse_of_not_mem hyu, (R yu g).reverse.append r',
      (R yu g).edges.reverse ++ L', s(some u, none) :: W.edges, ?_, ?_, ?_, ?_,
      Or.inr ⟨rfl, List.Perm.refl _⟩, ?_⟩
    · rw [Walk.edges_append, Walk.edges_reverse, List.map_append]
      have h1 : ((R yu g).edges.reverse.map ((fun e => (Classical.choose etr_ex X e))) ++ r'.edges.map ((fun e => (Classical.choose etr_ex X e)))).Perm
          (W.edges.map Sum.inl ++ ((R yu g).edges.reverse ++ L').map ((fun e => (Classical.choose etr_ex X e)))) := by
        refine (List.Perm.append_left _ e').trans ?_
        rw [List.map_append]
        exact perm_lc _ _ _
      refine h1.subperm.trans ?_
      rw [List.map_cons, List.cons_append]
      exact (List.sublist_cons_self _ _).subperm
    · rw [List.nodup_append]
      refine ⟨List.nodup_reverse.mpr (hR yu g).1.isTrail.edges_nodup, n', ?_⟩
      intro e he e2 he2 h; subst h
      exact dis e (List.mem_reverse.mp he) he2
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact fan_out_edges hR yu g e (List.mem_reverse.mp he)
      · exact o' e he
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact ⟨yu, g, List.mem_reverse.mp he, u, hua, List.mem_cons_self ..⟩
      · obtain ⟨γ, hγ, h1, β, h2, h3⟩ := p' e he
        exact ⟨γ, hγ, h1, β, h2, List.mem_cons_of_mem _ h3⟩
    · intro v hv h
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv
      rcases hv with hv | hv
      · exact (hR yu g).2 v hv (h ▸ u.2)
      · exact avoid_u u.2 hWA q' v hv (by rw [h]; rfl)
  | some z =>
    obtain ⟨r, L, e, n, o, p, q⟩ := flift_ss hR hRd D W hW
    exact ⟨z, (contr_adj.mp hz), collapse_of_mem z.2, r, L, W.edges, e.subperm, n, o, p, Or.inl (List.Perm.refl _),
      fun v hv h => avoid_u u.2 hWA q v hv (by rw [h]; rfl)⟩

omit hR hRd in
lemma rev_data {a b : V} {r : G.Walk a b} {L : List (Sym2 V)} {A : List (Sym2 (Option X))}
    (h : (r.edges.map ((fun e => (Classical.choose etr_ex X e)))).Subperm (A.map Sum.inl ++ L.map ((fun e => (Classical.choose etr_ex X e))))) :
    (r.reverse.edges.map ((fun e => (Classical.choose etr_ex X e)))).Subperm (A.map Sum.inl ++ L.map ((fun e => (Classical.choose etr_ex X e)))) := by
  rw [Walk.edges_reverse, List.map_reverse]
  exact (List.reverse_perm _).subperm.trans h

lemma portA_rev [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) {u : X} {yu : V} (hyu : yu ∉ X)
    (hyuA : ((Classical.choose contr_ex G X)).Adj (some u) none → G.Adj u yu) {zK : Option X}
    (hz : ((Classical.choose contr_ex G X)).Adj (some u) zK) (W : ((Classical.choose contr_ex G X)).Walk none zK) (hW : W.IsPath)
    (hWA : ∀ v ∈ W.support, v ∉ ({some u} : Set (Option X))) :
    ∃ z' : V, G.Adj u z' ∧ (@dite (Option X) (z' ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨z', zZh⟩) (fun _ => none)) = zK ∧ ∃ (r : G.Walk y z') (L : List (Sym2 V))
      (A : List (Sym2 (Option X))),
      (r.edges.map ((fun e => (Classical.choose etr_ex X e)))).Subperm (A.map Sum.inl ++ L.map ((fun e => (Classical.choose etr_ex X e)))) ∧ L.Nodup ∧
      (∀ e ∈ L, ∀ v ∈ e, v ∉ X) ∧ (∀ zZe ∈ L, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ A) ∧
      (A.Perm W.edges ∨ (zK = none ∧ A.Perm (s(some u, none) :: W.edges))) ∧
      ∀ v ∈ r.support, v ≠ u := by
  obtain ⟨z', h1, h2, r, L, A, e, n, o, p, c, q⟩ := portA hR hRd D hyu hyuA hz W.reverse
    hW.reverse (by simpa using hWA)
  refine ⟨z', h1, h2, r.reverse, L, A, rev_data e, n, o, p, ?_, by simpa using q⟩
  rw [Walk.edges_reverse] at c
  rcases c with c | ⟨c1, c2⟩
  · exact Or.inl (c.trans (List.reverse_perm _))
  · exact Or.inr ⟨c1, c2.trans ((List.reverse_perm _).cons _)⟩

lemma portB_rev [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) {u : X} {yu : V} (hyu : yu ∉ X)
    (hyuA : ((Classical.choose contr_ex G X)).Adj (some u) none → G.Adj u yu) {zK : Option X}
    (hz : ((Classical.choose contr_ex G X)).Adj (some u) zK) {t : X} (W : ((Classical.choose contr_ex G X)).Walk (some t) zK)
    (hW : W.IsPath) (hWA : ∀ v ∈ W.support, v ∉ ({some u} : Set (Option X))) :
    ∃ z' : V, G.Adj u z' ∧ (@dite (Option X) (z' ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨z', zZh⟩) (fun _ => none)) = zK ∧ ∃ (r : G.Walk t z') (L : List (Sym2 V))
      (A : List (Sym2 (Option X))),
      (r.edges.map ((fun e => (Classical.choose etr_ex X e)))).Subperm (A.map Sum.inl ++ L.map ((fun e => (Classical.choose etr_ex X e)))) ∧ L.Nodup ∧
      (∀ e ∈ L, ∀ v ∈ e, v ∉ X) ∧ (∀ zZe ∈ L, ∃ zZg zZhg, zZe ∈ (R zZg zZhg).edges ∧ ∃ zZb : X, G.Adj zZb zZg ∧ s(some zZb, none) ∈ A) ∧
      (A.Perm W.edges ∨ (zK = none ∧ A.Perm (s(some u, none) :: W.edges))) ∧
      ∀ v ∈ r.support, v ≠ u := by
  obtain ⟨z', h1, h2, r, L, A, e, n, o, p, c, q⟩ := portB hR hRd D hyu hyuA hz W.reverse
    hW.reverse (by simpa using hWA)
  refine ⟨z', h1, h2, r.reverse, L, A, rev_data e, n, o, p, ?_, by simpa using q⟩
  rw [Walk.edges_reverse] at c
  rcases c with c | ⟨c1, c2⟩
  · exact Or.inl (c.trans (List.reverse_perm _))
  · exact Or.inr ⟨c1, c2.trans ((List.reverse_perm _).cons _)⟩

end PortL
end Q36

namespace Q36
open SimpleGraph
section L4CD
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma not_mem_edges_of_avoid {W : Type*} {H : SimpleGraph W} {x z p q : W} (w : H.Walk p q)
    (h : ∀ v ∈ w.support, v ∉ ({x} : Set W)) : s(x, z) ∉ w.edges :=
  fun he => h x (w.fst_mem_support_of_mem_edges he) rfl

lemma exists_yu [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) {u : V} (hu : u ∈ X) : ∃ yu, yu ∉ X ∧
    (((Classical.choose contr_ex G X)).Adj (some ⟨u, hu⟩) none → G.Adj u yu) := by
  by_cases hex : ∃ y, y ∉ X ∧ G.Adj u y
  · obtain ⟨y, hy, h⟩ := hex; exact ⟨y, hy, fun _ => h⟩
  · obtain ⟨c, -, hc, -, -⟩ := D.2.2.2.2
    exact ⟨c, hc, fun h => absurd (contr_adj_sn.mp h) hex⟩

lemma L4_C [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G X))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G X))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G X)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G X)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G X))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G X))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G X))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _))))) {u b d : V} (hu : u ∈ X)
    (hb : b ∉ X) (hd : d ∈ X) (hdu : d ≠ u) {w : V} (hw : G.Adj u w) :
    ∃ w', G.Adj u w' ∧ w' ≠ w ∧ (∃ zZ1 zZ2, G.Adj u zZ1 ∧ G.Adj u zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ w' ∧ zZ2 ≠ w' ∧ (∃ (zZP : G.Walk zZ1 b) (zZQ : G.Walk b zZ2) (zZR : G.Walk w' d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({u}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({u}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({u}) : Set _))) := by
  classical
  obtain ⟨yu, hyu, hyuA⟩ := exists_yu D hu
  obtain ⟨R, hR, hRd⟩ := fan_bdry (NT3.compl D) (x := b) hb
  obtain ⟨wK, aw, nw, g⟩ := hH (some ⟨u, hu⟩) none (some ⟨d, hd⟩) (by simp)
    (by simpa using hdu) ((@dite (Option X) (w ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨w, zZh⟩) (fun _ => none))) (contr_adj_some_collapse hw)
  obtain ⟨w1, w2, a1, a2, d12, d1, d2, L⟩ := g
  obtain ⟨P, Q, S, hP, hQ, hS, hn, hPA, hQA, hSA⟩ := (Link3.paths L)
  obtain ⟨z1, b1, c1, r1, L1, A1, e1, n1, o1, p1, k1, s1⟩ := portA hR hRd D hyu hyuA a1 P hP hPA
  obtain ⟨z2, b2, c2, r2, L2, A2, e2, n2, o2, p2, k2, s2⟩ :=
    portA_rev hR hRd D hyu hyuA a2 Q hQ hQA
  obtain ⟨z3, b3, c3, r3, Lq3, A3, e3, n3, o3, p3, k3, s3⟩ := portB hR hRd D hyu hyuA aw S hS hSA
  have hA := nodupA hn (not_mem_edges_of_avoid P hPA) (not_mem_edges_of_avoid Q hQA)
    (not_mem_edges_of_avoid S hSA) k1 k2 k3 (fun h => d12 (h.1.trans h.2.symm))
    (fun h => d1 (h.1.trans h.2.symm)) (fun h => d2 (h.1.trans h.2.symm))
  refine ⟨z3, b3, fun h => nw (by rw [← c3, h]), z1, z2, b1, b2,
    fun h => d12 (by rw [← c1, ← c2, h]), fun h => d1 (by rw [← c1, ← c3, h]),
    fun h => d2 (by rw [← c2, ← c3, h]), r1, r2, r3,
    assemble3L D hRd hA e1 e2 e3 n1 n2 n3 o1 o2 o3 p1 p2 p3, fun v hv h => s1 v hv h,
    fun v hv h => s2 v hv h, fun v hv h => s3 v hv h⟩

lemma L4_D [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G X))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G X))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G X)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G X)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G X))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G X))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G X))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _))))) {u b d : V} (hu : u ∈ X)
    (hb : b ∈ X) (hd : d ∉ X) (hbu : b ≠ u) {w : V} (hw : G.Adj u w) :
    ∃ w', G.Adj u w' ∧ w' ≠ w ∧ (∃ zZ1 zZ2, G.Adj u zZ1 ∧ G.Adj u zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ w' ∧ zZ2 ≠ w' ∧ (∃ (zZP : G.Walk zZ1 b) (zZQ : G.Walk b zZ2) (zZR : G.Walk w' d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({u}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({u}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({u}) : Set _))) := by
  classical
  obtain ⟨yu, hyu, hyuA⟩ := exists_yu D hu
  obtain ⟨R, hR, hRd⟩ := fan_bdry (NT3.compl D) (x := d) hd
  obtain ⟨wK, aw, nw, g⟩ := hH (some ⟨u, hu⟩) (some ⟨b, hb⟩) none (by simpa using hbu)
    (by simp) ((@dite (Option X) (w ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨w, zZh⟩) (fun _ => none))) (contr_adj_some_collapse hw)
  obtain ⟨w1, w2, a1, a2, d12, d1, d2, L⟩ := g
  obtain ⟨P, Q, S, hP, hQ, hS, hn, hPA, hQA, hSA⟩ := (Link3.paths L)
  obtain ⟨z1, b1, c1, r1, L1, A1, e1, n1, o1, p1, k1, s1⟩ := portB hR hRd D hyu hyuA a1 P hP hPA
  obtain ⟨z2, b2, c2, r2, L2, A2, e2, n2, o2, p2, k2, s2⟩ :=
    portB_rev hR hRd D hyu hyuA a2 Q hQ hQA
  obtain ⟨z3, b3, c3, r3, Lq3, A3, e3, n3, o3, p3, k3, s3⟩ := portA hR hRd D hyu hyuA aw S hS hSA
  have hA := nodupA hn (not_mem_edges_of_avoid P hPA) (not_mem_edges_of_avoid Q hQA)
    (not_mem_edges_of_avoid S hSA) k1 k2 k3 (fun h => d12 (h.1.trans h.2.symm))
    (fun h => d1 (h.1.trans h.2.symm)) (fun h => d2 (h.1.trans h.2.symm))
  refine ⟨z3, b3, fun h => nw (by rw [← c3, h]), z1, z2, b1, b2,
    fun h => d12 (by rw [← c1, ← c2, h]), fun h => d1 (by rw [← c1, ← c3, h]),
    fun h => d2 (by rw [← c2, ← c3, h]), r1, r2, r3,
    assemble3L D hRd hA e1 e2 e3 n1 n2 n3 o1 o2 o3 p1 p2 p3, fun v hv h => s1 v hv h,
    fun v hv h => s2 v hv h, fun v hv h => s3 v hv h⟩

end L4CD
end Q36

namespace Q36
open SimpleGraph
section L4B
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma portC {u : X} {yu : V} (hyu : yu ∉ X)
    (hyuA : ((Classical.choose contr_ex G X)).Adj (some u) none → G.Adj u yu) {zK : Option X}
    (hz : ((Classical.choose contr_ex G X)).Adj (some u) zK) (W : ((Classical.choose contr_ex G X)).Walk zK none) (hW : W.IsPath)
    (hWA : ∀ v ∈ W.support, v ∉ ({some u} : Set (Option X))) :
    ∃ z' c : V, G.Adj u z' ∧ (@dite (Option X) (z' ∈ X) (Classical.propDecidable _) (fun zZh => some ⟨z', zZh⟩) (fun _ => none)) = zK ∧ c ∉ X ∧ ∃ (ρ : G.Walk z' c)
      (A : List (Sym2 (Option X))), (∀ v ∈ ρ.support, v ≠ u) ∧
      (∀ e ∈ ρ.edges, ∃ v ∈ e, v ∈ X) ∧ (ρ.edges.map ((fun e => (Classical.choose etr_ex X e)))).Subperm (A.map Sum.inl) ∧
      (∃ β : X, G.Adj β c ∧ s(some β, none) ∈ A) ∧
      (A.Perm W.edges ∨ (zK = none ∧ A.Perm (s(some u, none) :: W.edges))) := by
  cases zK with
  | none =>
    have hWn : W = Walk.nil := Walk.isPath_iff_eq_nil.mp hW
    subst hWn
    have hua := hyuA hz
    refine ⟨yu, yu, hua, collapse_of_not_mem hyu, hyu, Walk.nil, [s(some u, none)], ?_, by simp,
      by simp, ⟨u, hua, by simp⟩, Or.inr ⟨rfl, by simp⟩⟩
    intro v hv h; simp at hv; subst hv; exact hyu (h ▸ u.2)
  | some z =>
    obtain ⟨β, c, hc, hβc, hm, r, hrX, hrs, e⟩ := liftH_out W hW
    refine ⟨z, c, (contr_adj.mp hz), collapse_of_mem z.2, hc, r, W.edges, ?_, ?_, by rw [e],
      ⟨β, hβc, hm⟩, Or.inl (List.Perm.refl _)⟩
    · intro v hv h
      have := hrs v hv
      rw [h, collapse_of_mem u.2] at this
      exact hWA _ this rfl
    · intro e he
      induction e using Sym2.ind with
      | h a b =>
        rcases hrX a (r.fst_mem_support_of_mem_edges he) with ha | ha
        · exact ⟨a, Sym2.mem_mk_left _ _, ha⟩
        · rcases hrX b (r.snd_mem_support_of_mem_edges he) with hb | hb
          · exact ⟨b, Sym2.mem_mk_right _ _, hb⟩
          · have hab := r.adj_of_mem_edges he
            rw [ha, hb] at hab
            exact absurd hab (G.loopless.irrefl c)

lemma perm_glue {α : Type*} [DecidableEq α] (ra k1 k2 rb rc k3 : List α) :
    ((ra ++ k1) ++ (k2 ++ rb) ++ (rc ++ k3)).Perm ((ra ++ rb ++ rc) ++ [] ++ (k1 ++ k2 ++ k3)) :=
  List.perm_iff_count.mpr (fun x => by simp only [List.count_append, List.count_nil]; omega)

lemma glueB {u b d za zb zc ca cb cc : V} (hu : u ∈ X) (hb : b ∉ X) (hd : d ∉ X)
    (hca : ca ∉ X) (hcb : cb ∉ X) (hcc : cc ∉ X)
    (aa : G.Adj u za) (ab : G.Adj u zb) (dab : za ≠ zb) (dac : za ≠ zc) (dbc : zb ≠ zc)
    {ρa : G.Walk za ca} {ρb : G.Walk zb cb} {ρc : G.Walk zc cc}
    (sa : ∀ v ∈ ρa.support, v ≠ u) (sb : ∀ v ∈ ρb.support, v ≠ u) (sc : ∀ v ∈ ρc.support, v ≠ u)
    (ta : ∀ e ∈ ρa.edges, ∃ v ∈ e, v ∈ X) (tb : ∀ e ∈ ρb.edges, ∃ v ∈ e, v ∈ X)
    (tc : ∀ e ∈ ρc.edges, ∃ v ∈ e, v ∈ X) (hn : (ρa.edges ++ ρb.edges ++ ρc.edges).Nodup)
    (hK : (fun t2 s3 t3 => (∃ (zZP : (((Classical.choose contr_ex G Xᶜ))).Walk ((some ⟨ca, hca⟩)) ((some ⟨b, hb⟩))) (zZQ : (((Classical.choose contr_ex G Xᶜ))).Walk ((some ⟨b, hb⟩)) t2) (zZR : (((Classical.choose contr_ex G Xᶜ))).Walk s3 t3), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({none}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({none}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({none}) : Set _)))
      (some ⟨cb, hcb⟩) (some ⟨cc, hcc⟩) (some ⟨d, hd⟩)) :
    (∃ zZ1 zZ2, G.Adj u zZ1 ∧ G.Adj u zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zc ∧ zZ2 ≠ zc ∧ (∃ (zZP : G.Walk zZ1 b) (zZQ : G.Walk b zZ2) (zZR : G.Walk zc d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({u}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({u}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({u}) : Set _))) := by
  classical
  obtain ⟨k1, k2, k3, hkn, k1X, k2X, k3X⟩ := lift_in3 (X := Xᶜ) (Set.mem_singleton _) hK
  have ku : ∀ {p q : V} (k : G.Walk p q), (∀ v ∈ k.support, v ∈ Xᶜ) →
      ∀ v ∈ k.support, v ∉ ({u} : Set V) := by
    intro p q k hk v hv h
    rw [Set.mem_singleton_iff] at h; subst h; exact hk v hv hu
  refine ⟨za, zb, aa, ab, dab, dac, dbc, ρa.append k1, k2.append ρb.reverse, ρc.append k3, ?_,
    ?_, ?_, ?_⟩
  · simp only [Walk.edges_append, Walk.edges_reverse]
    refine (perm_glue _ _ _ _ _ _).nodup_iff.mpr ?_
    have hn' : (ρa.edges ++ ρb.edges.reverse ++ ρc.edges).Nodup := by
      rw [nodup3_iff] at hn ⊢
      obtain ⟨n1, n2, n3, d12, d13, d23⟩ := hn
      simp only [List.nodup_reverse, List.mem_reverse]
      exact ⟨n1, n2, n3, d12, d13, d23⟩
    rw [List.append_nil]
    rw [List.nodup_append]
    refine ⟨hn', hkn, ?_⟩
    rintro e he e' he' rfl
    have hY : ∀ v ∈ e, v ∉ X := by
      intro v hv
      simp only [List.mem_append] at he'
      rcases he' with (he' | he') | he'
      · simpa using edges_in_of_support (X := Xᶜ) k1 k1X e he' v hv
      · simpa using edges_in_of_support (X := Xᶜ) k2 k2X e he' v hv
      · simpa using edges_in_of_support (X := Xᶜ) k3 k3X e he' v hv
    simp only [List.mem_append, List.mem_reverse] at he
    obtain ⟨v, hv, hvX⟩ : ∃ v ∈ e, v ∈ X := by
      rcases he with (he | he) | he
      · exact ta e he
      · exact tb e he
      · exact tc e he
    exact hY v hv hvX
  · intro v hv
    rw [Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv
    · exact fun h => sa v hv h
    · exact ku k1 k1X v hv
  · intro v hv
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv
    rcases hv with hv | hv
    · exact ku k2 k2X v hv
    · exact fun h => sb v hv h
  · intro v hv
    rw [Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv
    · exact fun h => sc v hv h
    · exact ku k3 k3X v hv

end L4B
end Q36

namespace Q36
open SimpleGraph
section L4B2
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma L4_B [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G X))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G X))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G X)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G X)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G X))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G X))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G X))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _))))) (hK : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G Xᶜ))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G Xᶜ))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G Xᶜ)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G Xᶜ)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _))))) {u b d : V}
    (hu : u ∈ X) (hb : b ∉ X) (hd : d ∉ X) {w : V} (hw : G.Adj u w) :
    ∃ w', G.Adj u w' ∧ w' ≠ w ∧ (∃ zZ1 zZ2, G.Adj u zZ1 ∧ G.Adj u zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ w' ∧ zZ2 ≠ w' ∧ (∃ (zZP : G.Walk zZ1 b) (zZQ : G.Walk b zZ2) (zZR : G.Walk w' d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({u}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({u}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({u}) : Set _))) := by
  classical
  have hHc := (NT3.props D).1
  have hKc := (NT3.props (NT3.compl D)).1
  obtain ⟨yu, hyu, hyuA⟩ := exists_yu D hu
  have aw0 := contr_adj_some_collapse (X := X) (u := ⟨u, hu⟩) hw
  obtain ⟨wK, aw, nw, g⟩ := hH (some ⟨u, hu⟩) none none (by simp) (by simp) _ aw0
  obtain ⟨w2, a2, n2, n2', LH⟩ := Good.pick hHc aw g aw0 (Ne.symm nw)
  obtain ⟨P, Q, S, hP, hQ, hS, hn, hPA, hQA, hSA⟩ := (Link3.paths LH)
  have hQA' : ∀ v ∈ Q.reverse.support, v ∉ ({some ⟨u, hu⟩} : Set (Option X)) := by
    simpa using hQA
  obtain ⟨z1, c1, b1, k1, hc1, ρ1, A1, s1, t1, e1, ⟨β1, ab1, m1⟩, q1⟩ :=
    portC hyu hyuA aw0 P hP hPA
  obtain ⟨z2, c2, b2, k2, hc2, ρ2, A2, s2, t2, e2, ⟨β2, ab2, m2⟩, q2⟩ :=
    portC hyu hyuA a2 Q.reverse hQ.reverse hQA'
  obtain ⟨z3, c3, b3, k3, hc3, ρ3, A3, s3, t3, e3, ⟨β3, ab3, m3⟩, q3⟩ :=
    portC hyu hyuA aw S hS hSA
  have hW : (P.edges ++ Q.reverse.edges ++ S.edges).Nodup := by
    rw [nodup3_iff] at hn ⊢
    obtain ⟨n1, n2, n3, d12, d13, d23⟩ := hn
    simp only [Walk.edges_reverse, List.nodup_reverse, List.mem_reverse]
    exact ⟨n1, n2, n3, d12, d13, d23⟩
  have hA := nodupA hW (not_mem_edges_of_avoid P hPA) (not_mem_edges_of_avoid _ hQA')
    (not_mem_edges_of_avoid S hSA) q1 q2 q3 (fun h => n2' (h.2.trans h.1.symm))
    (fun h => nw (h.2.trans h.1.symm)) (fun h => n2 (h.1.trans h.2.symm))
  have dA := hA
  rw [nodup3_iff] at dA
  obtain ⟨-, -, -, d12, d13, d23⟩ := dA
  have c12 := partner_ne D (fun (h : β1 = β2) => d12 _ m1 (by rw [h]; exact m2)) ab1 ab2 hc1
  have c13 := partner_ne D (fun (h : β1 = β3) => d13 _ m1 (by rw [h]; exact m3)) ab1 ab3 hc1
  have c23 := partner_ne D (fun (h : β2 = β3) => d23 _ m2 (by rw [h]; exact m3)) ab2 ab3 hc2
  have hρ : (ρ1.edges ++ ρ2.edges ++ ρ3.edges).Nodup := by
    apply List.Nodup.of_map ((fun e => (Classical.choose etr_ex X e)))
    have sp : ((ρ1.edges ++ ρ2.edges ++ ρ3.edges).map ((fun e => (Classical.choose etr_ex X e)))).Subperm
        ((A1 ++ A2 ++ A3).map Sum.inl) := by
      simp only [List.map_append]; exact (e1.append e2).append e3
    obtain ⟨l, hp, hs⟩ := sp
    exact hp.nodup_iff.mp ((hA.map Sum.inl_injective).sublist hs)
  have kc : ∀ {c : V} (hc : c ∉ X) {β : X}, G.Adj β c →
      ((Classical.choose contr_ex G Xᶜ)).Adj none (some ⟨c, hc⟩) :=
    fun hc β h => contr_adj_ns.mpr ⟨β, by simpa using β.2, h.symm⟩
  have K1 := kc hc1 ab1
  have K2 := kc hc2 ab2
  have K3 := kc hc3 ab3
  have o12 : (some ⟨c1, hc1⟩ : Option (Xᶜ : Set V)) ≠ some ⟨c2, hc2⟩ := by simpa using c12
  have o13 : (some ⟨c1, hc1⟩ : Option (Xᶜ : Set V)) ≠ some ⟨c3, hc3⟩ := by simpa using c13
  have o23 : (some ⟨c2, hc2⟩ : Option (Xᶜ : Set V)) ≠ some ⟨c3, hc3⟩ := by simpa using c23
  obtain ⟨y', ay', ny', gK⟩ := hK none (some ⟨b, hb⟩) (some ⟨d, hd⟩) (by simp) (by simp) _ K1
  have hy : y' = some ⟨c2, hc2⟩ ∨ y' = some ⟨c3, hc3⟩ := by
    by_contra h
    push Not at h
    exact four_nbrs hKc K1.symm K2.symm K3.symm ay'.symm o12 o13 (Ne.symm ny') o23
      (Ne.symm h.1) (Ne.symm h.2)
  have dz12 : z1 ≠ z2 := fun h => n2' (by rw [← k1, ← k2, h])
  have dz13 : z1 ≠ z3 := fun h => nw (by rw [← k1, ← k3, h])
  have dz23 : z2 ≠ z3 := fun h => n2 (by rw [← k2, ← k3, h])
  rcases hy with rfl | rfl
  · obtain ⟨w4, a4, n4, n4', LK⟩ := Good.pick hKc ay' gK K1 (Ne.symm ny')
    have h4 : w4 = some ⟨c3, hc3⟩ := by
      by_contra h
      exact four_nbrs hKc K1.symm K2.symm K3.symm a4.symm o12 o13 (Ne.symm n4') o23
        (Ne.symm n4) (Ne.symm h)
    subst h4
    refine ⟨z2, b2, fun h => n2' (by rw [← k2, h]), glueB hu hb hd hc1 hc3 hc2 b1 b3 dz13 dz12
      (Ne.symm dz23) s1 s3 s2 t1 t3 t2 ?_ LK⟩
    rw [nodup3_iff] at hρ ⊢
    obtain ⟨n1, n2, n3, d12, d13, d23⟩ := hρ
    exact ⟨n1, n3, n2, d13, d12, fun e h h' => d23 e h' h⟩
  · obtain ⟨w4, a4, n4, n4', LK⟩ := Good.pick hKc ay' gK K1 (Ne.symm ny')
    have h4 : w4 = some ⟨c2, hc2⟩ := by
      by_contra h
      exact four_nbrs hKc K1.symm K2.symm K3.symm a4.symm o12 o13 (Ne.symm n4') o23
        (Ne.symm h) (Ne.symm n4)
    subst h4
    exact ⟨z3, b3, fun h => nw (by rw [← k3, h]),
      glueB hu hb hd hc1 hc2 hc3 b1 b2 dz12 dz13 dz23 s1 s2 s3 t1 t2 t3 hρ LK⟩

end L4B2
end Q36

namespace Q36
open SimpleGraph
section SuppP
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p q x1 x2 y1 y2 : V}

lemma hub_aux [Finite V] (D : (G.Adj p q ∧ (∀ zZz, G.Adj p zZz ↔ zZz = q ∨ zZz = x1 ∨ zZz = x2) ∧ (∀ zZz, G.Adj q zZz ↔ zZz = p ∨ zZz = y1 ∨ zZz = y2) ∧ x1 ≠ x2 ∧ y1 ≠ y2 ∧ ¬ G.Adj x1 x2 ∧ ¬ G.Adj y1 y2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ y1 ≠ p ∧ y2 ≠ p ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2)) (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) {u h o x y : V}
    (hh : h = p ∨ h = q) (huh : G.Adj u h) (hoh : G.Adj o h) (hou : o ≠ u) (hop : o ≠ p)
    (hoq : o ≠ q) (hup : u ≠ p) (huq : u ≠ q) (hx : x ≠ p) (hx' : x ≠ q) (hy : y ≠ p)
    (hy' : y ≠ q) (fx : x ≠ u) (fy : y ≠ u) (fxy : x ≠ y)
    (hadj : G.Adj x y ∨ (G.Adj x p ∧ G.Adj y p) ∨ (G.Adj x q ∧ G.Adj y q))
    (hm : s(h, o) ∈ (if G.Adj x y then [s((x : V), (y : V))] else if G.Adj x p ∧ G.Adj y p then [s((x : V), p), s(p, (y : V))] else [s((x : V), q), s(q, (y : V))])) : False := by
  have hpq := (SuppData.pq D)
  have hxh : x ≠ h := by rcases hh with rfl | rfl; exact hx; exact hx'
  have hyh : y ≠ h := by rcases hh with rfl | rfl; exact hy; exact hy'
  have four : ∀ {c c' : V}, c = p ∨ c = q → c' = p ∨ c' = q → c ≠ c' → G.Adj u c →
      ∀ {z1 z2 : V}, G.Adj z1 c → G.Adj z2 c → z1 ≠ z2 → z1 ≠ u → z2 ≠ u → z1 ≠ c' →
      z2 ≠ c' → False := by
    intro c c' hc hc' hcc' huc z1 z2 a1 a2 d12 d1u d2u d1c d2c
    have hcc : G.Adj c' c := by
      rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
      · exact absurd rfl hcc'
      · exact D.1.symm
      · exact D.1
      · exact absurd rfl hcc'
    have uc' : u ≠ c' := by rcases hc' with rfl | rfl; exact hup; exact huq
    exact four_nbrs hG hcc huc a1 a2 (Ne.symm uc') (Ne.symm d1c) (Ne.symm d2c) (Ne.symm d1u)
      (Ne.symm d2u) d12
  skip
  split_ifs at hm with h1 h2
  · simp only [List.mem_singleton, Sym2.eq_iff] at hm
    rcases hm with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact hxh e1.symm
    · exact hyh e1.symm
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Sym2.eq_iff] at hm
    rcases hm with (⟨e1, -⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, -⟩)
    · exact hxh e1.symm
    · rw [e1] at huh hoh; rw [e2] at hoh hou hoq
      exact four (Or.inl rfl) (Or.inr rfl) hpq huh hoh h2.2 fxy hou fy hoq hy'
    · rw [e1] at huh hoh; rw [e2] at hoh hou hoq
      exact four (Or.inl rfl) (Or.inr rfl) hpq huh hoh h2.1 (Ne.symm fxy) hou fx hoq hx'
    · exact hyh e1.symm
  · have h3 : G.Adj x q ∧ G.Adj y q := by
      rcases hadj with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Sym2.eq_iff] at hm
    rcases hm with (⟨e1, -⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, -⟩)
    · exact hxh e1.symm
    · rw [e1] at huh hoh; rw [e2] at hoh hou hop
      exact four (Or.inr rfl) (Or.inl rfl) (Ne.symm hpq) huh hoh h3.2 fxy hou fy hop hy
    · rw [e1] at huh hoh; rw [e2] at hoh hou hop
      exact four (Or.inr rfl) (Or.inl rfl) (Ne.symm hpq) huh hoh h3.1 (Ne.symm fxy) hou fx hop hx
    · exact hyh e1.symm

lemma hub_not_mem [Finite V] (D : (G.Adj p q ∧ (∀ zZz, G.Adj p zZz ↔ zZz = q ∨ zZz = x1 ∨ zZz = x2) ∧ (∀ zZz, G.Adj q zZz ↔ zZz = p ∨ zZz = y1 ∨ zZz = y2) ∧ x1 ≠ x2 ∧ y1 ≠ y2 ∧ ¬ G.Adj x1 x2 ∧ ¬ G.Adj y1 y2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ y1 ≠ p ∧ y2 ≠ p ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2)) (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) {u h o : V}
    (hh : h = p ∨ h = q) (huh : G.Adj u h) (hoh : G.Adj o h) (hou : o ≠ u) (hop : o ≠ p)
    (hoq : o ≠ q) (hup : u ≠ p) (huq : u ≠ q) {s t : {x : V // x ≠ p ∧ x ≠ q}}
    (w : ((Classical.choose supp_ex G p q)).Walk s t) (hw : ∀ v ∈ w.support, (v : V) ≠ u) :
    s(h, o) ∉ (w.darts.map fun d => (if G.Adj d.fst d.snd then [s((d.fst : V), (d.snd : V))] else if G.Adj d.fst p ∧ G.Adj d.snd p then [s((d.fst : V), p), s(p, (d.snd : V))] else [s((d.fst : V), q), s(q, (d.snd : V))])).flatten := by
  intro he
  obtain ⟨dd, hd, hm⟩ := mem_flatten_darts w he
  have fx : (dd.fst : V) ≠ u := hw _ (w.dart_fst_mem_support_of_mem_darts hd)
  have fy : (dd.snd : V) ≠ u := hw _ (w.dart_snd_mem_support_of_mem_darts hd)
  have hadj := dd.adj
  have fxy : (dd.fst : V) ≠ dd.snd := fun h => ((Classical.choose supp_ex G p q)).loopless.irrefl _
    (by rwa [Subtype.ext h] at hadj)
  have hadj' : G.Adj dd.fst dd.snd ∨ (G.Adj dd.fst p ∧ G.Adj dd.snd p) ∨
      (G.Adj dd.fst q ∧ G.Adj dd.snd q) := by
    rcases supp_adj.mp hadj with h | ⟨-, h | h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  exact hub_aux D hG hh huh hoh hou hop hoq hup huq dd.fst.2.1 dd.fst.2.2 dd.snd.2.1 dd.snd.2.2
    fx fy fxy hadj' hm

end SuppP
end Q36

namespace Q36
open SimpleGraph
section SuppP2
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p q x1 x2 y1 y2 : V}


lemma port_fwd (D : (G.Adj p q ∧ (∀ zZz, G.Adj p zZz ↔ zZz = q ∨ zZz = x1 ∨ zZz = x2) ∧ (∀ zZz, G.Adj q zZz ↔ zZz = p ∨ zZz = y1 ∨ zZz = y2) ∧ x1 ≠ x2 ∧ y1 ≠ y2 ∧ ¬ G.Adj x1 x2 ∧ ¬ G.Adj y1 y2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ y1 ≠ p ∧ y2 ≠ p ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2)) {u : V} (hu : u ≠ p ∧ u ≠ q) {z : V}
    (hz : G.Adj u z) : ∃ s : {x : V // x ≠ p ∧ x ≠ q}, ((Classical.choose supp_ex G p q)).Adj ⟨u, hu⟩ s ∧
      (z = s ∨ ((z = p ∨ z = q) ∧ G.Adj s z)) ∧ (s : V) ≠ u := by
  by_cases zp : z = p
  · subst zp
    have hu' := (D.2.1 u).1 hz.symm
    rcases hu' with h | h | h
    · exact absurd h hu.2
    · subst h
      refine ⟨⟨x2, (SuppData.x2p D), D.2.2.2.2.2.2.2.2.1⟩, (supp_adj.mpr (Or.inr ⟨D.2.2.2.1, Or.inl ⟨hz, (SuppData.px2 D).symm⟩⟩)),
        Or.inr ⟨Or.inl rfl, (SuppData.px2 D).symm⟩, Ne.symm D.2.2.2.1⟩
    · subst h
      refine ⟨⟨x1, (SuppData.x1p D), D.2.2.2.2.2.2.2.1⟩, (supp_adj.mpr (Or.inr ⟨Ne.symm D.2.2.2.1, Or.inl ⟨hz, (SuppData.px1 D).symm⟩⟩)),
        Or.inr ⟨Or.inl rfl, (SuppData.px1 D).symm⟩, D.2.2.2.1⟩
  by_cases zq : z = q
  · subst zq
    have hu' := (D.2.2.1 u).1 hz.symm
    rcases hu' with h | h | h
    · exact absurd h hu.1
    · subst h
      refine ⟨⟨y2, D.2.2.2.2.2.2.2.2.2.2.1, (SuppData.y2q D)⟩, (supp_adj.mpr (Or.inr ⟨D.2.2.2.2.1, Or.inr ⟨hz, (SuppData.qy2 D).symm⟩⟩)),
        Or.inr ⟨Or.inr rfl, (SuppData.qy2 D).symm⟩, Ne.symm D.2.2.2.2.1⟩
    · subst h
      refine ⟨⟨y1, D.2.2.2.2.2.2.2.2.2.1, (SuppData.y1q D)⟩, (supp_adj.mpr (Or.inr ⟨Ne.symm D.2.2.2.2.1, Or.inr ⟨hz, (SuppData.qy1 D).symm⟩⟩)),
        Or.inr ⟨Or.inr rfl, (SuppData.qy1 D).symm⟩, D.2.2.2.2.1⟩
  exact ⟨⟨z, zp, zq⟩, supp_adj.mpr (Or.inl hz), Or.inl rfl, (G.ne_of_adj hz).symm⟩

lemma port_bwd {u : V} {hu : u ≠ p ∧ u ≠ q} {s : {x : V // x ≠ p ∧ x ≠ q}}
    (hs : ((Classical.choose supp_ex G p q)).Adj ⟨u, hu⟩ s) : ∃ z, G.Adj u z ∧ (z = s ∨ ((z = p ∨ z = q) ∧ G.Adj s z)) := by
  rcases supp_adj.mp hs with h | ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨s, h, Or.inl rfl⟩
  · exact ⟨p, h1, Or.inr ⟨Or.inl rfl, h2⟩⟩
  · exact ⟨q, h1, Or.inr ⟨Or.inr rfl, h2⟩⟩

lemma port_func [Finite V] (D : (G.Adj p q ∧ (∀ zZz, G.Adj p zZz ↔ zZz = q ∨ zZz = x1 ∨ zZz = x2) ∧ (∀ zZz, G.Adj q zZz ↔ zZz = p ∨ zZz = y1 ∨ zZz = y2) ∧ x1 ≠ x2 ∧ y1 ≠ y2 ∧ ¬ G.Adj x1 x2 ∧ ¬ G.Adj y1 y2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ y1 ≠ p ∧ y2 ≠ p ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2)) (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) {u : V}
    (hu : u ≠ p ∧ u ≠ q) {z : V} (hz : G.Adj u z) {s s' : {x : V // x ≠ p ∧ x ≠ q}}
    (h : (z = s ∨ ((z = p ∨ z = q) ∧ G.Adj s z))) (h' : (z = s' ∨ ((z = p ∨ z = q) ∧ G.Adj s' z))) (hsu : (s : V) ≠ u) (hs'u : (s' : V) ≠ u) :
    s = s' := by
  apply Subtype.ext
  rcases h with h | ⟨hh, ha⟩ <;> rcases h' with h' | ⟨hh', ha'⟩
  · exact h.symm.trans h'
  · exfalso; rcases hh' with e | e
    · exact s.2.1 (h.symm.trans e)
    · exact s.2.2 (h.symm.trans e)
  · exfalso; rcases hh with e | e
    · exact s'.2.1 (h'.symm.trans e)
    · exact s'.2.2 (h'.symm.trans e)
  · by_contra hne
    have hzz : ∃ c, G.Adj c z ∧ c ≠ u ∧ c ≠ s ∧ c ≠ s' := by
      rcases hh with e | e
      · subst e; exact ⟨q, D.1.symm, hu.2.symm, s.2.2.symm, s'.2.2.symm⟩
      · subst e; exact ⟨p, D.1, hu.1.symm, s.2.1.symm, s'.2.1.symm⟩
    obtain ⟨c, hc, c1, c2, c3⟩ := hzz
    exact four_nbrs hG hc hz ha ha' c1 c2 c3 (Ne.symm hsu) (Ne.symm hs'u) hne

lemma port_walk (D : (G.Adj p q ∧ (∀ zZz, G.Adj p zZz ↔ zZz = q ∨ zZz = x1 ∨ zZz = x2) ∧ (∀ zZz, G.Adj q zZz ↔ zZz = p ∨ zZz = y1 ∨ zZz = y2) ∧ x1 ≠ x2 ∧ y1 ≠ y2 ∧ ¬ G.Adj x1 x2 ∧ ¬ G.Adj y1 y2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ y1 ≠ p ∧ y2 ≠ p ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2)) {u : V} {z : V}
    {s t : {x : V // x ≠ p ∧ x ≠ q}} (hzs : (z = s ∨ ((z = p ∨ z = q) ∧ G.Adj s z))) (hup : u ≠ p) (huq : u ≠ q)
    (W : ((Classical.choose supp_ex G p q)).Walk s t) (hW : ∀ v ∈ W.support, (v : V) ≠ u) :
    ∃ (r : G.Walk z t) (E : List (Sym2 V)),
      r.edges = E ++ (W.darts.map fun d => (if G.Adj d.fst d.snd then [s((d.fst : V), (d.snd : V))] else if G.Adj d.fst p ∧ G.Adj d.snd p then [s((d.fst : V), p), s(p, (d.snd : V))] else [s((d.fst : V), q), s(q, (d.snd : V))])).flatten ∧
      (E = [] ∨ ((z = p ∨ z = q) ∧ E = [s(z, s)])) ∧ ∀ v ∈ r.support, v ≠ u := by
  obtain ⟨r0, sr, e0⟩ := supp_lift_walk D W
  have av : ∀ v ∈ r0.support, v ≠ u := by
    intro v hv
    rcases sr v hv with ⟨y, hy, rfl⟩ | rfl | rfl
    · exact hW y hy
    · exact Ne.symm hup
    · exact Ne.symm huq
  rcases hzs with h | ⟨hh, ha⟩
  · subst h
    exact ⟨r0, [], by simp [e0], Or.inl rfl, av⟩
  · refine ⟨Walk.cons ha.symm r0, [s(z, s)], by simp [e0], Or.inr ⟨hh, rfl⟩, ?_⟩
    intro v hv
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · rcases hh with rfl | rfl; exact Ne.symm hup; exact Ne.symm huq
    · exact av v hv

end SuppP2
end Q36

namespace Q36
open SimpleGraph
section SuppP3
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p q x1 x2 y1 y2 : V}

lemma perm_supp4 {α : Type*} [DecidableEq α] (E1 F1 E2 F2 E3 F3 : List α) :
    ((E1 ++ F1) ++ (E2 ++ F2).reverse ++ (E3 ++ F3)).Perm ((E1 ++ E2 ++ E3) ++ (F1 ++ F2 ++ F3)) :=
  List.perm_iff_count.mpr (fun x => by simp only [List.count_append, List.count_reverse]; omega)

theorem L4_of_supp [Finite V] (D : (G.Adj p q ∧ (∀ zZz, G.Adj p zZz ↔ zZz = q ∨ zZz = x1 ∨ zZz = x2) ∧ (∀ zZz, G.Adj q zZz ↔ zZz = p ∨ zZz = y1 ∨ zZz = y2) ∧ x1 ≠ x2 ∧ y1 ≠ y2 ∧ ¬ G.Adj x1 x2 ∧ ¬ G.Adj y1 y2 ∧ x1 ≠ q ∧ x2 ≠ q ∧ y1 ≠ p ∧ y2 ≠ p ∧ x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2)) (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3))
    (hS : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose supp_ex G p q))).Adj zZu zZw → ∃ zZw2, (((Classical.choose supp_ex G p q))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose supp_ex G p q)))).Adj zZu zZ1 ∧ ((((Classical.choose supp_ex G p q)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose supp_ex G p q))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose supp_ex G p q))))).Walk zZb zZ2) (zZR : (((((Classical.choose supp_ex G p q))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _))))) {u b d : V} (hu : u ≠ p ∧ u ≠ q) (hb : b ≠ p ∧ b ≠ q)
    (hd : d ≠ p ∧ d ≠ q) (hbu : b ≠ u) (hdu : d ≠ u) {w : V} (hw : G.Adj u w) :
    ∃ w', G.Adj u w' ∧ w' ≠ w ∧ (∃ zZ1 zZ2, G.Adj u zZ1 ∧ G.Adj u zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ w' ∧ zZ2 ≠ w' ∧ (∃ (zZP : G.Walk zZ1 b) (zZQ : G.Walk b zZ2) (zZR : G.Walk w' d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({u}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({u}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({u}) : Set _))) := by
  obtain ⟨ws, aws, pws, nws⟩ := port_fwd D hu hw
  obtain ⟨s3, a3, n3, g⟩ := hS ⟨u, hu⟩ ⟨b, hb⟩ ⟨d, hd⟩ (fun h => hbu (congrArg Subtype.val h))
    (fun h => hdu (congrArg Subtype.val h)) ws aws
  obtain ⟨s1, s2, a1, a2, d12, d13, d23, P, Q, S, hn, hPA, hQA, hSA⟩ := g
  have nu : ∀ {s : {x : V // x ≠ p ∧ x ≠ q}}, ((Classical.choose supp_ex G p q)).Adj ⟨u, hu⟩ s → (s : V) ≠ u :=
    by
      intro s h e
      have : s = ⟨u, hu⟩ := Subtype.ext e
      rw [this] at h; exact ((Classical.choose supp_ex G p q)).loopless.irrefl _ h
  have av : ∀ {x y : {x : V // x ≠ p ∧ x ≠ q}} (W : ((Classical.choose supp_ex G p q)).Walk x y),
      (∀ v ∈ W.support, v ∉ ({⟨u, hu⟩} : Set {x : V // x ≠ p ∧ x ≠ q})) →
      ∀ v ∈ W.support, (v : V) ≠ u :=
    fun W h v hv e => h v hv (Subtype.ext e)
  obtain ⟨z1, b1, c1⟩ := port_bwd a1
  obtain ⟨z2, b2, c2⟩ := port_bwd a2
  obtain ⟨z3, b3, c3⟩ := port_bwd a3
  have avQ : ∀ v ∈ Q.reverse.support, (v : V) ≠ u := by
    intro v hv; rw [Walk.support_reverse, List.mem_reverse] at hv; exact av Q hQA v hv
  obtain ⟨r1, E1, e1, k1, t1⟩ := port_walk D c1 hu.1 hu.2 P (av P hPA)
  obtain ⟨r2, E2, e2, k2, t2⟩ := port_walk D c2 hu.1 hu.2 Q.reverse avQ
  obtain ⟨r3, E3, e3, k3, t3⟩ := port_walk D c3 hu.1 hu.2 S (av S hSA)
  have hz12 : z1 ≠ z2 := by
    rintro rfl; exact d12 (port_func D hG hu b1 c1 c2 (nu a1) (nu a2))
  have hz13 : z1 ≠ z3 := by
    rintro rfl; exact d13 (port_func D hG hu b1 c1 c3 (nu a1) (nu a3))
  have hz23 : z2 ≠ z3 := by
    rintro rfl; exact d23 (port_func D hG hu b2 c2 c3 (nu a2) (nu a3))
  refine ⟨z3, b3, ?_, z1, z2, b1, b2, hz12, hz13, hz23, r1, r2.reverse, r3, ?_,
    fun v hv h => t1 v hv h, fun v hv h => t2 v (by simpa using hv) h, fun v hv h => t3 v hv h⟩
  · rintro rfl; exact n3 (port_func D hG hu b3 c3 pws (nu a3) nws)

  rw [nodup3_iff] at hn
  obtain ⟨n1, n2, n3', dd12, dd13, dd23⟩ := hn
  have tP : P.IsTrail := ⟨n1⟩
  have tQ : Q.reverse.IsTrail := ⟨by simpa using n2⟩
  have tS : S.IsTrail := ⟨n3'⟩
  have dd12' : ∀ e ∈ P.edges, e ∉ Q.reverse.edges := by simpa using dd12
  have dd23' : ∀ e ∈ Q.reverse.edges, e ∉ S.edges := by simpa using dd23
  rw [Walk.edges_reverse, e1, e2, e3]
  refine (perm_supp4 _ _ _ _ _ _).nodup_iff.mpr ?_
  have hpq := (SuppData.pq D)

  have hubE : ∀ {z : V} {s : {x : V // x ≠ p ∧ x ≠ q}} {E : List (Sym2 V)},
      G.Adj u z → ((Classical.choose supp_ex G p q)).Adj ⟨u, hu⟩ s →
      (E = [] ∨ ((z = p ∨ z = q) ∧ E = [s(z, ↑s)])) → (z = s ∨ ((z = p ∨ z = q) ∧ G.Adj s z)) →
      ∀ e ∈ E, ∀ {x y : {x : V // x ≠ p ∧ x ≠ q}} (W : ((Classical.choose supp_ex G p q)).Walk x y),
        (∀ v ∈ W.support, (v : V) ≠ u) →
        e ∉ (W.darts.map fun d => (if G.Adj d.fst d.snd then [s((d.fst : V), (d.snd : V))] else if G.Adj d.fst p ∧ G.Adj d.snd p then [s((d.fst : V), p), s(p, (d.snd : V))] else [s((d.fst : V), q), s(q, (d.snd : V))])).flatten := by
    intro z s E hz hs hE hzs e he x y W hW
    rcases hE with rfl | ⟨hh, rfl⟩
    · simp at he
    · rw [List.mem_singleton] at he; subst he
      have ha : G.Adj s z := by
        rcases hzs with h | ⟨-, h⟩
        · exfalso; rcases hh with e | e
          · exact s.2.1 (h.symm.trans e)
          · exact s.2.2 (h.symm.trans e)
        · exact h
      exact hub_not_mem D hG hh hz ha (nu hs) s.2.1 s.2.2 hu.1 hu.2 W hW
  have hubD : ∀ {z z' : V} {s s' : {x : V // x ≠ p ∧ x ≠ q}} {E E' : List (Sym2 V)},
      (E = [] ∨ ((z = p ∨ z = q) ∧ E = [s(z, ↑s)])) →
      (E' = [] ∨ ((z' = p ∨ z' = q) ∧ E' = [s(z', ↑s')])) → s ≠ s' → ∀ e ∈ E, e ∉ E' := by
    intro z z' s s' E E' hE hE' hss e he he'
    rcases hE with rfl | ⟨hh, rfl⟩
    · simp at he
    rcases hE' with rfl | ⟨hh', rfl⟩
    · simp at he'
    rw [List.mem_singleton] at he he'
    rw [he] at he'
    rcases Sym2.eq_iff.mp he' with ⟨-, h⟩ | ⟨h, -⟩
    · exact hss (Subtype.ext h)
    · rcases hh with e | e
      · exact s'.2.1 (h.symm.trans e)
      · exact s'.2.2 (h.symm.trans e)
  have hEn : ∀ {z : V} {s : V} {E : List (Sym2 V)}, (E = [] ∨ ((z = p ∨ z = q) ∧ E = [s(z, s)])) →
      E.Nodup := by
    intro z s E hE; rcases hE with rfl | ⟨-, rfl⟩ <;> simp
  rw [List.nodup_append]
  refine ⟨nodup3 (hEn k1) (hEn k2) (hEn k3) (hubD k1 k2 d12) (hubD k1 k3 d13) (hubD k2 k3 d23),
    nodup3 (supp_lift_nodup (SuppData.pq D) (SuppData.twoP D) (SuppData.twoQ D) P tP) (supp_lift_nodup (SuppData.pq D) (SuppData.twoP D) (SuppData.twoQ D) _ tQ)
      (supp_lift_nodup (SuppData.pq D) (SuppData.twoP D) (SuppData.twoQ D) S tS)
      (fun e h h' => supp_lift_disjoint (SuppData.pq D) (SuppData.twoP D) (SuppData.twoQ D) P _ dd12' h h')
      (fun e h h' => supp_lift_disjoint (SuppData.pq D) (SuppData.twoP D) (SuppData.twoQ D) P S dd13 h h')
      (fun e h h' => supp_lift_disjoint (SuppData.pq D) (SuppData.twoP D) (SuppData.twoQ D) _ S dd23' h h'), ?_⟩
  rintro e he e' he' rfl
  simp only [List.mem_append] at he he'
  have avP := av P hPA
  have avS := av S hSA
  rcases he with (he | he) | he
  · rcases he' with (he' | he') | he'
    · exact hubE b1 a1 k1 c1 e he P avP he'
    · exact hubE b1 a1 k1 c1 e he _ avQ he'
    · exact hubE b1 a1 k1 c1 e he S avS he'
  · rcases he' with (he' | he') | he'
    · exact hubE b2 a2 k2 c2 e he P avP he'
    · exact hubE b2 a2 k2 c2 e he _ avQ he'
    · exact hubE b2 a2 k2 c2 e he S avS he'
  · rcases he' with (he' | he') | he'
    · exact hubE b3 a3 k3 c3 e he P avP he'
    · exact hubE b3 a3 k3 c3 e he _ avQ he'
    · exact hubE b3 a3 k3 c3 e he S avS he'

end SuppP3
end Q36

namespace Q36
open SimpleGraph
section L4base
variable {V : Type*} {G : SimpleGraph V}

lemma L4_bb [Finite V] (hc : G.IsEdgeConnected 3) {u b : V} (hbu : b ≠ u) (w0 : V) :
    ∃ w', G.Adj u w' ∧ w' ≠ w0 ∧ (∃ zZ1 zZ2, G.Adj u zZ1 ∧ G.Adj u zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ w' ∧ zZ2 ≠ w' ∧ (∃ (zZP : G.Walk zZ1 b) (zZQ : G.Walk b zZ2) (zZR : G.Walk w' b), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({u}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({u}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({u}) : Set _))) := by
  classical
  haveI := Fintype.ofFinite V
  obtain ⟨w, P, winj, wadj, hv, hp, hd⟩ := fan3 hc hbu
  have av : ∀ i, ∀ x ∈ (P i).support, x ∉ ({u} : Set V) := by
    intro i x hx h; rw [Set.mem_singleton_iff] at h; subst h; exact hv i hx
  have mk : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → (∃ zZ1 zZ2, G.Adj u zZ1 ∧ G.Adj u zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ ((w i)) ∧ zZ2 ≠ ((w i)) ∧ (∃ (zZP : G.Walk zZ1 b) (zZQ : G.Walk b zZ2) (zZR : G.Walk (((w i))) b), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({u}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({u}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({u}) : Set _))) := by
    intro i j k hij hik hjk
    refine ⟨w j, w k, (wadj j).symm, (wadj k).symm, winj.ne hjk, winj.ne (Ne.symm hij),
      winj.ne (Ne.symm hik), (P j).reverse, P k, (P i).reverse, ?_, by simpa using av j, av k,
      by simpa using av i⟩
    simp only [Walk.edges_reverse]
    refine nodup3 (List.nodup_reverse.mpr (hp j).isTrail.edges_nodup) (hp k).isTrail.edges_nodup
      (List.nodup_reverse.mpr (hp i).isTrail.edges_nodup) ?_ ?_ ?_
    · intro e h h'; exact hd j k hjk e (List.mem_reverse.mp h) h'
    · intro e h h'; exact hd j i (Ne.symm hij) e (List.mem_reverse.mp h) (List.mem_reverse.mp h')
    · intro e h h'; exact hd k i (Ne.symm hik) e h (List.mem_reverse.mp h')
  by_cases h0 : w 0 = w0
  · refine ⟨w 1, (wadj 1).symm, fun h => winj.ne (show (1 : Fin 3) ≠ 0 by decide) (h.trans h0.symm),
      mk 1 0 2 (by decide) (by decide) (by decide)⟩
  · exact ⟨w 0, (wadj 0).symm, h0, mk 0 1 2 (by decide) (by decide) (by decide)⟩

lemma third_nbr [Finite V] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) {u o1 o2 : V} (h1 : G.Adj u o1) (h2 : G.Adj u o2)
    (h12 : o1 ≠ o2) : ∃ t, G.Adj u t ∧ t ≠ o1 ∧ t ≠ o2 := by
  by_contra hno
  push Not at hno
  obtain ⟨w1, w2, w3, d12, d13, d23, he⟩ := nbr_three hG u
  have r : ∀ t, G.Adj u t → t = o1 ∨ t = o2 := by
    intro t ht; by_cases h : t = o1
    · exact Or.inl h
    · exact Or.inr (hno t ht h)
  exact pigeon23 (r _ ((he w1).2 (Or.inl rfl))) (r _ ((he w2).2 (Or.inr (Or.inl rfl))))
    (r _ ((he w3).2 (Or.inr (Or.inr rfl)))) d12 d13 d23

lemma good_out {u b d o o' t : V} (hou : G.Adj u o) (hod : G.Adj o d) (ho'u : G.Adj u o')
    (ho'b : G.Adj o' b) (htu : G.Adj u t) (hoo' : o ≠ o') (hto : t ≠ o) (hto' : t ≠ o')
    (hob : o ≠ b) (ho'd : o' ≠ d) (hbu : b ≠ u) (hdu : d ≠ u) (htb : t = b ∨ G.Adj b t) :
    (∃ zZ1 zZ2, G.Adj u zZ1 ∧ G.Adj u zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ o ∧ zZ2 ≠ o ∧ (∃ (zZP : G.Walk zZ1 b) (zZQ : G.Walk b zZ2) (zZR : G.Walk o d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({u}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({u}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({u}) : Set _))) := by
  have nu : ∀ x, G.Adj u x → x ≠ u := fun x h e => G.loopless.irrefl u (e ▸ h)
  refine ⟨o', t, ho'u, htu, Ne.symm hto', Ne.symm hoo', hto, ?_⟩
  rcases htb with rfl | hbt
  · refine ⟨Walk.cons ho'b Walk.nil, Walk.nil, Walk.cons hod Walk.nil, ?_, ?_, ?_, ?_⟩
    · have : s(o', t) ≠ s(o, d) := by
        intro h; rcases Sym2.eq_iff.mp h with h | h
        · exact hoo' h.1.symm
        · exact ho'd h.1
      simp [this]
    · intro x hx h; simp at hx h; rcases hx with rfl | rfl
      · exact nu _ ho'u h
      · exact hbu h
    · intro x hx h; simp at hx h; subst hx; exact hbu h
    · intro x hx h; simp at hx h; rcases hx with rfl | rfl
      · exact nu _ hou h
      · exact hdu h
  · refine ⟨Walk.cons ho'b Walk.nil, Walk.cons hbt Walk.nil, Walk.cons hod Walk.nil, ?_, ?_, ?_, ?_⟩
    · have e1 : s(o', b) ≠ s(b, t) := by
        intro h; rcases Sym2.eq_iff.mp h with h | h
        · exact G.loopless.irrefl b (h.1 ▸ ho'b)
        · exact hto' h.1.symm
      have e2 : s(o', b) ≠ s(o, d) := by
        intro h; rcases Sym2.eq_iff.mp h with h | h
        · exact hoo' h.1.symm
        · exact ho'd h.1
      have e3 : s(b, t) ≠ s(o, d) := by
        intro h; rcases Sym2.eq_iff.mp h with h | h
        · exact hob h.1.symm
        · exact hto h.2
      simp [e1, e2, e3]
    · intro x hx h; simp at hx h; rcases hx with rfl | rfl
      · exact nu _ ho'u h
      · exact hbu h
    · intro x hx h; simp at hx h; rcases hx with rfl | rfl
      · exact hbu h
      · exact nu _ htu h
    · intro x hx h; simp at hx h; rcases hx with rfl | rfl
      · exact nu _ hou h
      · exact hdu h

theorem l4base [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) {u b d : V}
    (hbu : b ≠ u) (hdu : d ≠ u) (hbd : b ≠ d)
    (hT : ∀ p q, G.Adj p q → (p = u ∨ p = b ∨ p = d) ∨ (q = u ∨ q = b ∨ q = d))
    {w : V} : ∃ w', G.Adj u w' ∧ w' ≠ w ∧ (∃ zZ1 zZ2, G.Adj u zZ1 ∧ G.Adj u zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ w' ∧ zZ2 ≠ w' ∧ (∃ (zZP : G.Walk zZ1 b) (zZQ : G.Walk b zZ2) (zZR : G.Walk w' d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({u}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({u}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({u}) : Set _))) := by
  have outN : ∀ z, ¬(z = u ∨ z = b ∨ z = d) → ∀ y, G.Adj z y → y = u ∨ y = b ∨ y = d :=
    fun z hz y hy => (hT z y hy).resolve_left hz
  have out_adj : ∀ z, ¬(z = u ∨ z = b ∨ z = d) → G.Adj z u ∧ G.Adj z b ∧ G.Adj z d := by
    intro z hz
    refine ⟨adj_of_three hG (outN z hz), adj_of_three hG (u2 := u) (u3 := d) (fun y hy => ?_),
      adj_of_three hG (u2 := u) (u3 := b) (fun y hy => ?_)⟩
    · have := outN z hz y hy; tauto
    · have := outN z hz y hy; tauto
  have nu : ∀ x, G.Adj u x → x ≠ u := fun x h e => G.loopless.irrefl u (e ▸ h)
  by_cases h5 : 5 ≤ Fintype.card V
  · obtain ⟨o1, o2, h1, h2, h12⟩ := two_outside h5 u b d
    have h1' : ¬(o1 = u ∨ o1 = b ∨ o1 = d) := by simpa using h1
    have h2' : ¬(o2 = u ∨ o2 = b ∨ o2 = d) := by simpa using h2
    obtain ⟨a1u, a1b, a1d⟩ := out_adj o1 h1'
    obtain ⟨a2u, a2b, a2d⟩ := out_adj o2 h2'
    push Not at h1' h2'
    have ndu : ¬ G.Adj u d := by
      intro hud
      have nub : ¬ G.Adj u b := fun hub => four_nbrs hG hud.symm a1u a2u hub.symm
        (Ne.symm h1'.2.2) (Ne.symm h2'.2.2) (Ne.symm hbd) h12 h1'.2.1 h2'.2.1
      have ndb : ¬ G.Adj d b := fun hdb => four_nbrs hG hud a1d a2d hdb.symm
        (Ne.symm h1'.1) (Ne.symm h2'.1) (Ne.symm hbu) h12 h1'.2.1 h2'.2.1
      have r : ∀ y, G.Adj b y → y = o1 ∨ y = o2 := by
        intro y hy
        by_cases hyT : y = u ∨ y = b ∨ y = d
        · exfalso
          rcases hyT with rfl | rfl | rfl
          · exact nub hy.symm
          · exact G.loopless.irrefl _ hy
          · exact ndb hy.symm
        · have hyu := (out_adj y hyT).1
          push Not at hyT
          by_contra hne
          push Not at hne
          exact four_nbrs hG hud.symm a1u a2u hyu (Ne.symm h1'.2.2) (Ne.symm h2'.2.2)
            (Ne.symm hyT.2.2) h12 (Ne.symm hne.1) (Ne.symm hne.2)
      obtain ⟨w1, w2, w3, d12, d13, d23, he⟩ := nbr_three hG b
      exact pigeon23 (r _ ((he w1).2 (Or.inl rfl))) (r _ ((he w2).2 (Or.inr (Or.inl rfl))))
        (r _ ((he w3).2 (Or.inr (Or.inr rfl)))) d12 d13 d23
    obtain ⟨t, htu, t1, t2⟩ := third_nbr hG a1u.symm a2u.symm h12
    have htb : t = b ∨ G.Adj b t := by
      by_cases hT' : t = u ∨ t = b ∨ t = d
      · rcases hT' with rfl | h | rfl
        · exact absurd rfl (nu _ htu)
        · exact Or.inl h
        · exact absurd htu ndu
      · exact Or.inr (out_adj t hT').2.1.symm
    by_cases hw1 : w = o1
    · subst hw1
      exact ⟨o2, a2u.symm, Ne.symm h12, good_out a2u.symm a2d a1u.symm a1b htu (Ne.symm h12) t2 t1
        h2'.2.1 h1'.2.2 hbu hdu htb⟩
    · exact ⟨o1, a1u.symm, Ne.symm hw1, good_out a1u.symm a1d a2u.symm a2b htu h12 t1 t2
        h1'.2.1 h2'.2.2 hbu hdu htb⟩
  · push Not at h5
    have A : ∀ {x y : V}, x ≠ y → G.Adj x y := fun h => all_adj_small hG h5 h
    obtain ⟨n, hnu, hnb, hnd⟩ := third_nbr hG (A (Ne.symm hbu)) (A (Ne.symm hdu)) hbd
    have nn := nu n hnu
    by_cases hwn : w = n
    · subst hwn
      refine ⟨d, A (Ne.symm hdu), Ne.symm hnd, b, w, A (Ne.symm hbu), hnu, Ne.symm hnb, hbd, hnd,
        Walk.nil, Walk.cons (A (Ne.symm hnb)) Walk.nil, Walk.nil, by simp, ?_, ?_, ?_⟩
      · intro x hx h; simp at hx h; subst hx; exact hbu h
      · intro x hx h; simp at hx h; rcases hx with rfl | rfl
        · exact hbu h
        · exact nn h
      · intro x hx h; simp at hx h; subst hx; exact hdu h
    · refine ⟨n, hnu, Ne.symm hwn, b, d, A (Ne.symm hbu), A (Ne.symm hdu), hbd, Ne.symm hnb,
        Ne.symm hnd, Walk.nil, Walk.cons (A hbd) Walk.nil, Walk.cons (A hnd) Walk.nil, ?_, ?_, ?_,
        ?_⟩
      · have : s(b, d) ≠ s(n, d) := by
          intro h; rcases Sym2.eq_iff.mp h with h | h
          · exact hnb h.1.symm
          · exact hbd h.1
        simp [this]
      · intro x hx h; simp at hx h; subst hx; exact hbu h
      · intro x hx h; simp at hx h; rcases hx with rfl | rfl
        · exact hbu h
        · exact hdu h
      · intro x hx h; simp at hx h; rcases hx with rfl | rfl
        · exact nn h
        · exact hdu h

end L4base
end Q36

namespace Q36
open SimpleGraph
section L4ind
variable {V : Type*} {G : SimpleGraph V} {X : Set V}

lemma L4_stepX [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G X))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G X))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G X)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G X)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G X))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G X))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G X))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _))))) (hK : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G Xᶜ))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G Xᶜ))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G Xᶜ)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G Xᶜ)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _)))))
    {u b d : V} (hu : u ∈ X) (hbu : b ≠ u) (hdu : d ≠ u) {w : V} (hw : G.Adj u w) :
    ∃ w', G.Adj u w' ∧ w' ≠ w ∧ (∃ zZ1 zZ2, G.Adj u zZ1 ∧ G.Adj u zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ w' ∧ zZ2 ≠ w' ∧ (∃ (zZP : G.Walk zZ1 b) (zZQ : G.Walk b zZ2) (zZR : G.Walk w' d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({u}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({u}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({u}) : Set _))) := by
  by_cases hb : b ∈ X <;> by_cases hd : d ∈ X
  · exact L4_A D hH hu hb hd hbu hdu hw
  · exact L4_D D hH hu hb hd hbu hw
  · exact L4_C D hH hu hb hd hdu hw
  · exact L4_B D hH hK hu hb hd hw

lemma L4_of_cut [Finite V] (D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (X : Set _) ∧ zZy ∉ (X : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ X ∧ zZb ∈ X ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ X ∧ zZd ∉ X ∧ zZc ≠ zZd)) (hH : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G X))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G X))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G X)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G X)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G X))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G X))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G X))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _))))) (hK : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G Xᶜ))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G Xᶜ))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G Xᶜ)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G Xᶜ)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G Xᶜ))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _)))))
    (hK' : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose contr_ex G Xᶜᶜ))).Adj zZu zZw → ∃ zZw2, (((Classical.choose contr_ex G Xᶜᶜ))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose contr_ex G Xᶜᶜ)))).Adj zZu zZ1 ∧ ((((Classical.choose contr_ex G Xᶜᶜ)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose contr_ex G Xᶜᶜ))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose contr_ex G Xᶜᶜ))))).Walk zZb zZ2) (zZR : (((((Classical.choose contr_ex G Xᶜᶜ))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _))))) : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, G.Adj zZu zZw → ∃ zZw2, G.Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, G.Adj zZu zZ1 ∧ G.Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : G.Walk zZ1 zZb) (zZQ : G.Walk zZb zZ2) (zZR : G.Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _)))) := by
  intro u b d hbu hdu w hw
  by_cases hu : u ∈ X
  · exact L4_stepX D hH hK hu hbu hdu hw
  · exact L4_stepX (NT3.compl D) hK hK' hu hbu hdu hw

end L4ind
section L4ind2

theorem L4_all : ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n → (∀ zZv, (G.neighborSet zZv).ncard = 3) →
    G.IsEdgeConnected 3 → (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, G.Adj zZu zZw → ∃ zZw2, G.Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, G.Adj zZu zZ1 ∧ G.Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : G.Walk zZ1 zZb) (zZQ : G.Walk zZb zZ2) (zZR : G.Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _)))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G _ hn hG hc
  subst hn
  have IH : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < Fintype.card V →
      (∀ zZv, (H.neighborSet zZv).ncard = 3) → H.IsEdgeConnected 3 → (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, H.Adj zZu zZw → ∃ zZw2, H.Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, H.Adj zZu zZ1 ∧ H.Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : H.Walk zZ1 zZb) (zZQ : H.Walk zZb zZ2) (zZR : H.Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _)))) := by
    intro W _ H hW hH hHc
    classical
    exact ih _ hW W H rfl hH hHc
  by_cases hN : (∀ zZZ, ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (zZZ : Set _) ∧ zZy ∉ (zZZ : Set _)}).encard ≤ 3 → ∀ zZa zZb zZc zZd, zZa ∈ zZZ → zZb ∈ zZZ → zZa ≠ zZb → zZc ∉ zZZ → zZd ∉ zZZ → zZc ≠ zZd → False)
  · intro u b d hbu hdu w hw
    by_cases hbd : b = d
    · subst hbd; exact L4_bb hc hbu w
    let T : V → Prop := fun p => p = u ∨ p = b ∨ p = d
    by_cases hb : ∀ p q, G.Adj p q → T p ∨ T q
    · exact l4base hG hbu hdu hbd hb
    · push Not at hb
      obtain ⟨p, q, hpq, hp, hq⟩ := hb
      simp only [T, not_or] at hp hq
      have h5 : 5 ≤ Fintype.card V := five_le_card (a := u) (b := b) (c := d) (d := p) (e := q)
        (Ne.symm hbu) (Ne.symm hdu) (fun h => hp.1 h.symm) (fun h => hq.1 h.symm) hbd
        (fun h => hp.2.1 h.symm) (fun h => hq.2.1 h.symm) (fun h => hp.2.2 h.symm)
        (fun h => hq.2.2 h.symm) (G.ne_of_adj hpq)
      obtain ⟨y1, y2, z1, z2, D, hnt⟩ := suppData_of hG hc hN h5 hpq
      have hS : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, (((Classical.choose supp_ex G p q))).Adj zZu zZw → ∃ zZw2, (((Classical.choose supp_ex G p q))).Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, ((((Classical.choose supp_ex G p q)))).Adj zZu zZ1 ∧ ((((Classical.choose supp_ex G p q)))).Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : (((((Classical.choose supp_ex G p q))))).Walk zZ1 zZb) (zZQ : (((((Classical.choose supp_ex G p q))))).Walk zZb zZ2) (zZR : (((((Classical.choose supp_ex G p q))))).Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _)))) := IH _ ((Classical.choose supp_ex G p q))
        (Fintype.card_subtype_lt (p := fun v => v ≠ p ∧ v ≠ q) (x := p) (by simp))
        (supp_cubic D hG) (supp_isEdgeConnected D hc hnt)
      exact L4_of_supp D hG hS ⟨fun h => hp.1 h.symm, fun h => hq.1 h.symm⟩
        ⟨fun h => hp.2.1 h.symm, fun h => hq.2.1 h.symm⟩
        ⟨fun h => hp.2.2 h.symm, fun h => hq.2.2 h.symm⟩ hbu hdu hw
  · skip
    push Not at hN
    obtain ⟨Z, h3, a, b, c, d, ha, hb, hab, hc', hd, hcd, -⟩ := hN
    classical
    have D : ((∀ zZv, (G.neighborSet zZv).ncard = 3) ∧ G.IsEdgeConnected 3 ∧ ({zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard ≤ 3 ∧ (∃ zZa zZb, zZa ∈ Z ∧ zZb ∈ Z ∧ zZa ≠ zZb) ∧ ∃ zZc zZd, zZc ∉ Z ∧ zZd ∉ Z ∧ zZc ≠ zZd) := ⟨hG, hc, h3, ⟨a, b, ha, hb, hab⟩, ⟨c, d, hc', hd, hcd⟩⟩
    obtain ⟨hHc, hHe, hKc, hKe⟩ := (NT3.props D)
    obtain ⟨-, -, hKc', hKe'⟩ := (NT3.props (NT3.compl D))
    refine L4_of_cut D (IH _ _ (card_option_lt Z hc' hd hcd) hHc hHe)
      (IH _ _ (card_option_lt Zᶜ (c := a) (d := b) (by simpa using ha) (by simpa using hb) hab)
        hKc hKe) ?_
    refine IH _ _ ?_ hKc' hKe'
    exact card_option_lt Zᶜᶜ (by simpa using hc') (by simpa using hd) hcd

theorem L4_cubic (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) (hc : G.IsEdgeConnected 3) : (∀ zZu zZb zZd, zZb ≠ zZu → zZd ≠ zZu → ∀ zZw, G.Adj zZu zZw → ∃ zZw2, G.Adj zZu zZw2 ∧ zZw2 ≠ zZw ∧ (∃ zZ1 zZ2, G.Adj zZu zZ1 ∧ G.Adj zZu zZ2 ∧ zZ1 ≠ zZ2 ∧ zZ1 ≠ zZw2 ∧ zZ2 ≠ zZw2 ∧ (∃ (zZP : G.Walk zZ1 zZb) (zZQ : G.Walk zZb zZ2) (zZR : G.Walk zZw2 zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ (({zZu}) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ (({zZu}) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ (({zZu}) : Set _)))) :=
  L4_all _ V G rfl hG hc

theorem L5_cubic (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : (∀ zZv, (G.neighborSet zZv).ncard = 3)) (hc : G.IsEdgeConnected 3) : (∀ zZa zZb zZc zZd, zZa ≠ zZb → zZa ≠ zZc → zZb ≠ zZc → zZb ≠ zZd → zZc ≠ zZd → (∃ (zZP : G.Walk zZa zZb) (zZQ : G.Walk zZb zZc) (zZR : G.Walk zZc zZd), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _))) :=
  L5_cubic_of_L4 (fun W _ _ H _ hH hHc => L4_cubic W H hH hHc) V G hG hc

end L4ind2
end Q36

namespace Q36
open SimpleGraph
section Gad1


lemma csucc_lt {m j : ℕ} (h : j < m) : (if j + 1 = m then 0 else j + 1) < m := by
  skip; split_ifs <;> omega

lemma csucc_ne {m j : ℕ} (hm : 2 ≤ m) (h : j < m) : (if j + 1 = m then 0 else j + 1) ≠ j := by
  skip; split_ifs <;> omega

lemma csucc_inj {m j k : ℕ} (hj : j < m) (hk : k < m) (h : (if j + 1 = m then 0 else j + 1) = (if k + 1 = m then 0 else k + 1)) : j = k := by
  skip; split_ifs at h <;> omega

lemma csucc_csucc_ne {m j : ℕ} (hm : 3 ≤ m) (h : j < m) : (if (((if j + 1 = m then 0 else j + 1))) + 1 = m then 0 else (((if j + 1 = m then 0 else j + 1))) + 1) ≠ j := by
  skip; split_ifs <;> omega

lemma csucc_surj {m j : ℕ} (hm : 1 ≤ m) (h : j < m) : ∃ k < m, (if k + 1 = m then 0 else k + 1) = j := by
  by_cases h0 : j = 0
  · exact ⟨m - 1, by omega, by skip; split_ifs <;> omega⟩
  · exact ⟨j - 1, by omega, by skip; split_ifs <;> omega⟩

lemma ncard_three_of_iff {α : Type*} {S : Set α} {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h : ∀ y, y ∈ S ↔ y = a ∨ y = b ∨ y = c) : S.ncard = 3 := by
  have : S = {a, b, c} := by ext y; simp [h y]
  rw [this, Set.ncard_eq_three]
  exact ⟨a, b, c, hab, hac, hbc, rfl⟩

lemma three_le_encard {α : Type*} {S : Set α} {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : (3 : ℕ∞) ≤ S.encard := by
  have h3 : ({a, b, c} : Set α).encard = 3 := by
    rw [Set.encard_eq_three]; exact ⟨a, b, c, hab, hac, hbc, rfl⟩
  rw [← h3]
  apply Set.encard_le_encard
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

lemma exists_ne_of_three_le {α : Type*} {S : Set α} (h : (3 : ℕ∞) ≤ S.encard) (e0 : α) :
    ∃ e ∈ S, e ≠ e0 := by
  by_contra hno
  push Not at hno
  have : S ⊆ {e0} := fun e he => hno e he
  have := (Set.encard_le_encard this).trans (by simp : ({e0} : Set α).encard ≤ 1)
  have := h.trans this
  norm_num at this

lemma exists_two_of_three_le {α : Type*} {S : Set α} (h : (3 : ℕ∞) ≤ S.encard) (e0 e1 : α) :
    ∃ e ∈ S, e ≠ e0 ∧ e ≠ e1 := by
  by_contra hno
  push Not at hno
  have : S ⊆ {e0, e1} := fun e he => by
    by_cases h0 : e = e0
    · simp [h0]
    · simp [hno e he h0]
  have h2 : ({e0, e1} : Set α).encard ≤ 2 := by
    refine (Set.encard_insert_le _ _).trans ?_
    rw [Set.encard_singleton]; norm_num
  have := (Set.encard_le_encard this).trans h2
  have := h.trans this
  norm_num at this

end Gad1
end Q36

namespace Q36
open SimpleGraph
section Gad2
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]


lemma nbl_length (v : V) : ((G.neighborFinset v).toList).length = G.degree v := by
  simp [card_neighborFinset_eq_degree]

lemma nbl_nodup (v : V) : ((G.neighborFinset v).toList).Nodup := Finset.nodup_toList _

lemma mem_nbl {v w : V} : w ∈ (G.neighborFinset v).toList ↔ G.Adj v w := by simp []


variable {G}

lemma adj_nb (v : V) (j : Fin (G.degree v)) : G.Adj v (((G.neighborFinset v).toList[j.val]'(by simpa [card_neighborFinset_eq_degree] using j.2))) :=
  (mem_nbl G).mp (List.getElem_mem _)

lemma nb_inj {v : V} {j j' : Fin (G.degree v)} (h : ((G.neighborFinset v).toList[j.val]'(by simpa [card_neighborFinset_eq_degree] using j.2)) = ((G.neighborFinset v).toList[j'.val]'(by simpa [card_neighborFinset_eq_degree] using j'.2))) : j = j' :=
  Fin.ext ((nbl_nodup G v).getElem_inj_iff.mp h)

lemma exists_nb {v w : V} (h : G.Adj v w) : ∃ j : Fin (G.degree v), ((G.neighborFinset v).toList[j.val]'(by simpa [card_neighborFinset_eq_degree] using j.2)) = w := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp ((mem_nbl G).mpr h)
  exact ⟨⟨i, by rw [← nbl_length G v]; exact hi⟩, e⟩

variable (G)



theorem G1_ex : ∃ g : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      SimpleGraph ((Σ zZv : _, Fin (G.degree zZv) × Fin 3)),
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)),
      (g G).Adj x y ↔ x ≠ y ∧ (((x.1 = y.1 ∧ ((x.2.2 = 0 ∧ y.2.2 = 0 ∧ y.2.1.val = (if x.2.1.val + 1 = ((G.degree x.1)) then 0 else x.2.1.val + 1)) ∨ (x.2.2 = 2 ∧ y.2.2 = 2 ∧ y.2.1.val = (if x.2.1.val + 1 = ((G.degree x.1)) then 0 else x.2.1.val + 1)) ∨ (x.2.1.val = y.2.1.val ∧ x.2.2 = 1 ∧ (y.2.2 = 0 ∨ y.2.2 = 2)))) ∨ (x.2.2 = 1 ∧ y.2.2 = 1 ∧ ((G.neighborFinset x.1).toList[x.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using x.2.1.2)) = y.1 ∧ ((G.neighborFinset y.1).toList[y.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using y.2.1.2)) = x.1)) ∨ ((y.1 = x.1 ∧ ((y.2.2 = 0 ∧ x.2.2 = 0 ∧ x.2.1.val = (if y.2.1.val + 1 = ((G.degree y.1)) then 0 else y.2.1.val + 1)) ∨ (y.2.2 = 2 ∧ x.2.2 = 2 ∧ x.2.1.val = (if y.2.1.val + 1 = ((G.degree y.1)) then 0 else y.2.1.val + 1)) ∨ (y.2.1.val = x.2.1.val ∧ y.2.2 = 1 ∧ (x.2.2 = 0 ∨ x.2.2 = 2)))) ∨ (y.2.2 = 1 ∧ x.2.2 = 1 ∧ ((G.neighborFinset y.1).toList[y.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using y.2.1.2)) = x.1 ∧ ((G.neighborFinset x.1).toList[x.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using x.2.1.2)) = y.1))) :=
  ⟨by intro V _ _ G _; exact SimpleGraph.fromRel (fun x y : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => ((x.1 = y.1 ∧ ((x.2.2 = 0 ∧ y.2.2 = 0 ∧ y.2.1.val = (if x.2.1.val + 1 = ((G.degree x.1)) then 0 else x.2.1.val + 1)) ∨ (x.2.2 = 2 ∧ y.2.2 = 2 ∧ y.2.1.val = (if x.2.1.val + 1 = ((G.degree x.1)) then 0 else x.2.1.val + 1)) ∨ (x.2.1.val = y.2.1.val ∧ x.2.2 = 1 ∧ (y.2.2 = 0 ∨ y.2.2 = 2)))) ∨ (x.2.2 = 1 ∧ y.2.2 = 1 ∧ ((G.neighborFinset x.1).toList[x.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using x.2.1.2)) = y.1 ∧ ((G.neighborFinset y.1).toList[y.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using y.2.1.2)) = x.1))),
   by intros; exact SimpleGraph.fromRel_adj _ _ _⟩

theorem G1_adj0 {x y : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)} : (Classical.choose G1_ex G).Adj x y ↔ x ≠ y ∧ (((x.1 = y.1 ∧ ((x.2.2 = 0 ∧ y.2.2 = 0 ∧ y.2.1.val = (if x.2.1.val + 1 = ((G.degree x.1)) then 0 else x.2.1.val + 1)) ∨ (x.2.2 = 2 ∧ y.2.2 = 2 ∧ y.2.1.val = (if x.2.1.val + 1 = ((G.degree x.1)) then 0 else x.2.1.val + 1)) ∨ (x.2.1.val = y.2.1.val ∧ x.2.2 = 1 ∧ (y.2.2 = 0 ∨ y.2.2 = 2)))) ∨ (x.2.2 = 1 ∧ y.2.2 = 1 ∧ ((G.neighborFinset x.1).toList[x.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using x.2.1.2)) = y.1 ∧ ((G.neighborFinset y.1).toList[y.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using y.2.1.2)) = x.1)) ∨ ((y.1 = x.1 ∧ ((y.2.2 = 0 ∧ x.2.2 = 0 ∧ x.2.1.val = (if y.2.1.val + 1 = ((G.degree y.1)) then 0 else y.2.1.val + 1)) ∨ (y.2.2 = 2 ∧ x.2.2 = 2 ∧ x.2.1.val = (if y.2.1.val + 1 = ((G.degree y.1)) then 0 else y.2.1.val + 1)) ∨ (y.2.1.val = x.2.1.val ∧ y.2.2 = 1 ∧ (x.2.2 = 0 ∨ x.2.2 = 2)))) ∨ (y.2.2 = 1 ∧ x.2.2 = 1 ∧ ((G.neighborFinset y.1).toList[y.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using y.2.1.2)) = x.1 ∧ ((G.neighborFinset x.1).toList[x.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using x.2.1.2)) = y.1))) :=
  Classical.choose_spec G1_ex G x y


lemma G1_adj {x y : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)} : ((Classical.choose G1_ex G)).Adj x y ↔ x ≠ y ∧ (((x.1 = y.1 ∧ ((x.2.2 = 0 ∧ y.2.2 = 0 ∧ y.2.1.val = (if x.2.1.val + 1 = ((G.degree x.1)) then 0 else x.2.1.val + 1)) ∨ (x.2.2 = 2 ∧ y.2.2 = 2 ∧ y.2.1.val = (if x.2.1.val + 1 = ((G.degree x.1)) then 0 else x.2.1.val + 1)) ∨ (x.2.1.val = y.2.1.val ∧ x.2.2 = 1 ∧ (y.2.2 = 0 ∨ y.2.2 = 2)))) ∨ (x.2.2 = 1 ∧ y.2.2 = 1 ∧ ((G.neighborFinset x.1).toList[x.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using x.2.1.2)) = y.1 ∧ ((G.neighborFinset y.1).toList[y.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using y.2.1.2)) = x.1)) ∨ ((y.1 = x.1 ∧ ((y.2.2 = 0 ∧ x.2.2 = 0 ∧ x.2.1.val = (if y.2.1.val + 1 = ((G.degree y.1)) then 0 else y.2.1.val + 1)) ∨ (y.2.2 = 2 ∧ x.2.2 = 2 ∧ x.2.1.val = (if y.2.1.val + 1 = ((G.degree y.1)) then 0 else y.2.1.val + 1)) ∨ (y.2.1.val = x.2.1.val ∧ y.2.2 = 1 ∧ (x.2.2 = 0 ∨ x.2.2 = 2)))) ∨ (y.2.2 = 1 ∧ x.2.2 = 1 ∧ ((G.neighborFinset y.1).toList[y.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using y.2.1.2)) = x.1 ∧ ((G.neighborFinset x.1).toList[x.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using x.2.1.2)) = y.1))) := by
  exact G1_adj0 G

end Gad2
end Q36

namespace Q36
open SimpleGraph
section Gad3
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma sig_eq {v : V} {a b : Fin (G.degree v) × Fin 3} (h1 : a.1.val = b.1.val) (h2 : a.2 = b.2) :
    (⟨v, a⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) = ⟨v, b⟩ := congrArg (Sigma.mk v) (Prod.ext (Fin.ext h1) h2)

lemma nbrs_ring (hm : ∀ v, 3 ≤ G.degree v) (v : V) (j : Fin (G.degree v)) (t : Fin 3)
    (ht : t = 0 ∨ t = 2) : (((Classical.choose G1_ex G)).neighborSet ⟨v, j, t⟩).ncard = 3 := by
  have m3 := hm v
  have hj := j.2
  obtain ⟨k, hk, hkj⟩ := csucc_surj (m := G.degree v) (by omega) hj
  have t1 : t ≠ 1 := by rcases ht with rfl | rfl <;> decide
  let a : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) := ⟨v, ⟨(if j + 1 = ((G.degree v)) then 0 else j + 1), csucc_lt hj⟩, t⟩
  let b : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) := ⟨v, ⟨k, hk⟩, t⟩
  let c : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) := ⟨v, j, 1⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.2.1.val) h
    simp only [a, b] at this
    apply csucc_csucc_ne m3 hk
    rw [hkj]; exact this
  have hac : a ≠ c := by
    intro h; have := congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.2.2) h; exact t1 this
  have hbc : b ≠ c := by
    intro h; have := congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.2.2) h; exact t1 this
  refine ncard_three_of_iff hab hac hbc (fun y => ?_)
  rw [mem_neighborSet, G1_adj]
  obtain ⟨w, k', s⟩ := y
  constructor
  · rintro ⟨hne, h | h⟩
    · skip
      simp only at h
      rcases h with ⟨hw, h⟩ | ⟨h, -⟩
      · subst hw
        rcases h with ⟨h0, hs, e⟩ | ⟨h0, hs, e⟩ | ⟨-, h, -⟩
        · left; exact sig_eq e (by simp only; rw [hs, h0])
        · left; exact sig_eq e (by simp only; rw [hs, h0])
        · exact absurd h t1
      · exact absurd h t1
    · skip
      simp only at h
      rcases h with ⟨hw, h⟩ | ⟨-, h, -⟩
      · subst hw
        rcases h with ⟨hs, ht', e⟩ | ⟨hs, ht', e⟩ | ⟨e, hs, -⟩
        · right; left
          refine sig_eq (csucc_inj k'.2 hk (by rw [← e, hkj])) (by rw [hs, ht'])
        · right; left
          refine sig_eq (csucc_inj k'.2 hk (by rw [← e, hkj])) (by rw [hs, ht'])
        · right; right; exact sig_eq e hs
      · exact absurd h t1
  · rintro (h | h | h)
    · rw [h]
      refine ⟨fun e => csucc_ne (by omega) hj (congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.2.1.val) e.symm), ?_⟩
      left; skip
      rcases ht with rfl | rfl
      · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · rw [h]
      refine ⟨fun e => ?_, ?_⟩
      · have := congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.2.1.val) e
        simp only [b] at this
        rw [← this] at hkj
        exact csucc_ne (by omega) hj hkj
      right; skip
      rcases ht with rfl | rfl
      · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, hkj.symm⟩⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, hkj.symm⟩)⟩
    · rw [h]
      refine ⟨fun e => t1 (congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.2.2) e), ?_⟩
      right; skip
      exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, ht⟩)⟩

lemma nbrs_port (v : V) (j : Fin (G.degree v)) :
    (((Classical.choose G1_ex G)).neighborSet ⟨v, j, 1⟩).ncard = 3 := by
  obtain ⟨k, hk⟩ := exists_nb (adj_nb v j).symm
  have hw : ((G.neighborFinset v).toList[j.val]'(by simpa [card_neighborFinset_eq_degree] using j.2)) ≠ v := (G.ne_of_adj (adj_nb v j)).symm
  let a : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) := ⟨v, j, 0⟩
  let b : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) := ⟨v, j, 2⟩
  let c : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) := ⟨((G.neighborFinset v).toList[j.val]'(by simpa [card_neighborFinset_eq_degree] using j.2)), k, 1⟩
  have hab : a ≠ b := by
    intro h; have := congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.2.2) h; simp [a, b] at this
  have hac : a ≠ c := by
    intro h; have := congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.1) h; exact hw this.symm
  have hbc : b ≠ c := by
    intro h; have := congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.1) h; exact hw this.symm
  refine ncard_three_of_iff hab hac hbc (fun y => ?_)
  rw [mem_neighborSet, G1_adj]
  obtain ⟨w, k', s⟩ := y
  constructor
  · rintro ⟨hne, h | h⟩
    · skip
      simp only at h
      rcases h with ⟨hw', h⟩ | ⟨-, hs, e1, e2⟩
      · subst hw'
        rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨e, -, hs | hs⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · left; exact sig_eq e.symm (by simp only; rw [hs])
        · right; left; exact sig_eq e.symm (by simp only; rw [hs])
      · right; right
        subst e1
        have : k' = k := nb_inj (e2.trans hk.symm)
        subst this
        rw [hs]
    · skip
      simp only at h
      rcases h with ⟨hw', h⟩ | ⟨hs, -, e1, e2⟩
      · subst hw'
        rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h | h⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · right; right
        subst e2
        have : k' = k := nb_inj (e1.trans hk.symm)
        subst this
        rw [hs]
  · rintro (h | h | h)
    · rw [h]
      refine ⟨fun e => (by decide : (1 : Fin 3) ≠ 0) (congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.2.2) e), ?_⟩
      left; skip
      exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, Or.inl rfl⟩)⟩
    · rw [h]
      refine ⟨fun e => (by decide : (1 : Fin 3) ≠ 2) (congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.2.2) e), ?_⟩
      left; skip
      exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, Or.inr rfl⟩)⟩
    · rw [h]
      refine ⟨fun e => hw (congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.1) e).symm, ?_⟩
      left; skip
      exact Or.inr ⟨rfl, rfl, rfl, hk⟩

theorem G1_cubic (hm : ∀ v, 3 ≤ G.degree v) : (∀ zZv, ((((Classical.choose G1_ex G))).neighborSet zZv).ncard = 3) := by
  rintro ⟨v, j, t⟩
  have : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp
  rcases this with rfl | rfl | rfl
  · exact nbrs_ring hm v j 0 (Or.inl rfl)
  · exact nbrs_port v j
  · exact nbrs_ring hm v j 2 (Or.inr rfl)

end Gad3
end Q36

namespace Q36
section Gad4

lemma csucc_mod {m x : ℕ} (hm : 0 < m) : (if ((x % m)) + 1 = m then 0 else ((x % m)) + 1) = (x + 1) % m := by
  rw [Nat.add_mod x 1 m]
  have h1 := Nat.mod_lt x hm
  by_cases hm1 : m = 1
  · subst hm1; simp [Nat.mod_one]
  rw [Nat.one_mod_eq_one.mpr hm1]
  skip
  split_ifs with h
  · rw [h, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (a := x % m + 1) (by omega)]

lemma no_change_iter {m : ℕ} (hm : 0 < m) (f : ℕ → Prop) (s : ℕ) :
    ∀ t, (∀ i < t, (f ((s + i) % m) ↔ f ((if (((s + i) % m)) + 1 = m then 0 else (((s + i) % m)) + 1)))) →
      (f ((s + t) % m) ↔ f (s % m)) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro h
    rw [← ih (fun i hi => h i (by omega)), h t (by omega), csucc_mod hm, Nat.add_assoc]

lemma cyc_two {m : ℕ} (hm : 3 ≤ m) (f : ℕ → Prop) {j1 j2 : ℕ} (h1 : j1 < m) (h2 : j2 < m)
    (f1 : f j1) (f2 : ¬ f j2) : ∃ a b, a < m ∧ b < m ∧ a ≠ b ∧ ¬ (f a ↔ f ((if a + 1 = m then 0 else a + 1))) ∧
      ¬ (f b ↔ f ((if b + 1 = m then 0 else b + 1))) := by
  have hm0 : 0 < m := by omega

  have one : ∃ a < m, ¬ (f a ↔ f ((if a + 1 = m then 0 else a + 1))) := by
    by_contra hno
    push Not at hno
    have key := no_change_iter hm0 f j1 ((j2 + m - j1) % m) (fun i _ =>
      hno _ (Nat.mod_lt _ hm0))
    have e : (j1 + (j2 + m - j1) % m) % m = j2 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : j1 + (j2 + m - j1) = j2 + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    rw [e, Nat.mod_eq_of_lt h1] at key
    exact f2 (key.mpr f1)
  obtain ⟨a, ha, hfa⟩ := one
  by_contra hno
  have hother : ∀ b < m, b ≠ a → (f b ↔ f ((if b + 1 = m then 0 else b + 1))) := by
    intro b hb hba
    by_contra hc
    exact hno ⟨a, b, ha, hb, Ne.symm hba, hfa, hc⟩
  have key := no_change_iter hm0 f (a + 1) (m - 1) (fun i hi => by
    apply hother _ (Nat.mod_lt _ hm0)
    intro e
    rcases Nat.lt_or_ge (a + 1 + i) m with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at e; omega
    · rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at e; omega)
  have e1 : (a + 1 + (m - 1)) % m = a := by
    have : a + 1 + (m - 1) = a + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have e2 : (a + 1) % m = (if a + 1 = m then 0 else a + 1) := by rw [← csucc_mod hm0, Nat.mod_eq_of_lt ha]
  rw [e1, e2] at key
  exact hfa key

end Gad4
end Q36

namespace Q36
open SimpleGraph
section Gad5
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma adj_ring {v : V} (j : Fin (G.degree v)) (r : Fin 3) (hr : r = 0 ∨ r = 2)
    (hm : 2 ≤ G.degree v) :
    ((Classical.choose G1_ex G)).Adj ⟨v, j, r⟩ ⟨v, ⟨(if j + 1 = ((G.degree v)) then 0 else j + 1), csucc_lt j.2⟩, r⟩ := by
  rw [G1_adj]
  refine ⟨fun e => csucc_ne hm j.2 (congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.2.1.val) e).symm, Or.inl ?_⟩
  skip
  rcases hr with rfl | rfl
  · exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩

lemma adj_spoke {v : V} (j : Fin (G.degree v)) (r : Fin 3) (hr : r = 0 ∨ r = 2) :
    ((Classical.choose G1_ex G)).Adj ⟨v, j, 1⟩ ⟨v, j, r⟩ := by
  rw [G1_adj]
  refine ⟨fun e => ?_, Or.inl ?_⟩
  · have : (1 : Fin 3) = r := congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.2.2) e
    rcases hr with rfl | rfl <;> exact absurd this (by decide)
  · skip; exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, hr⟩)⟩

lemma adj_ext {v w : V} {j : Fin (G.degree v)} {k : Fin (G.degree w)} (h1 : ((G.neighborFinset v).toList[j.val]'(by simpa [card_neighborFinset_eq_degree] using j.2)) = w)
    (h2 : ((G.neighborFinset w).toList[k.val]'(by simpa [card_neighborFinset_eq_degree] using k.2)) = v) : ((Classical.choose G1_ex G)).Adj ⟨v, j, 1⟩ ⟨w, k, 1⟩ := by
  rw [G1_adj]
  refine ⟨fun e => ?_, Or.inl (Or.inr ⟨rfl, rfl, h1, h2⟩)⟩
  have := congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.1) e
  simp only at this
  subst this
  exact G.loopless.irrefl _ (h1 ▸ adj_nb v j)

lemma cross {W : Type*} {H : SimpleGraph W} {Z : Set W} {x y : W} (h : H.Adj x y)
    (hz : ¬ (x ∈ Z ↔ y ∈ Z)) : s(x, y) ∈ {zZe | zZe ∈ H.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} := by
  by_cases hx : x ∈ Z
  · exact mem_cutE h hx (fun hy => hz ⟨fun _ => hy, fun _ => hx⟩)
  · have hy : y ∈ Z := by by_contra hy; exact hz ⟨fun h => absurd h hx, fun h => absurd h hy⟩
    rw [Sym2.eq_swap]; exact mem_cutE h.symm hy hx


lemma inside_mk {v : V} {x y : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)} (hx : x.1 = v) (hy : y.1 = v) : (∀ zZx ∈ (s(x, y)), zZx.1 = v) := by
  intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption

end Gad5
end Q36

namespace Q36
open SimpleGraph
section Gad6
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]


lemma ne_of_tag {x y z w : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)} (h1 : x.2.2 ≠ z.2.2) (h2 : x.2.2 ≠ w.2.2) :
    s(x, y) ≠ s(z, w) := by
  intro h
  have : x ∈ s(z, w) := h ▸ Sym2.mem_mk_left x y
  rcases Sym2.mem_iff.mp this with rfl | rfl
  · exact h1 rfl
  · exact h2 rfl

lemma ne_of_idx {x y z w : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)} (h1 : x.2.1.val ≠ z.2.1.val) (h2 : x.2.1.val ≠ w.2.1.val) :
    s(x, y) ≠ s(z, w) := by
  intro h
  have : x ∈ s(z, w) := h ▸ Sym2.mem_mk_left x y
  rcases Sym2.mem_iff.mp this with rfl | rfl
  · exact h1 rfl
  · exact h2 rfl

lemma ring_case {v : V} (hm : 3 ≤ G.degree v) (Z : Set ((Σ zZv : _, Fin (G.degree zZv) × Fin 3))) (r r' : Fin 3)
    (hr : r = 0 ∧ r' = 2 ∨ r = 2 ∧ r' = 0) {j1 j2 : Fin (G.degree v)}
    (f1 : (⟨v, j1, r⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z) (f2 : (⟨v, j2, r⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z) : (∃ zZe1 zZe2 zZe3, zZe1 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ∧ zZe2 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ∧ zZe3 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ∧ zZe1 ≠ zZe2 ∧ zZe1 ≠ zZe3 ∧ zZe2 ≠ zZe3 ∧ (∀ zZx ∈ zZe1, zZx.1 = v) ∧ (∀ zZx ∈ zZe2, zZx.1 = v) ∧ (∀ zZx ∈ zZe3, zZx.1 = v)) := by
  have hr0 : r = 0 ∨ r = 2 := by rcases hr with h | h; exact Or.inl h.1; exact Or.inr h.1
  have hr0' : r' = 0 ∨ r' = 2 := by rcases hr with h | h; exact Or.inr h.2; exact Or.inl h.2
  have hrr : r ≠ r' := by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have r1 : r ≠ 1 := by rcases hr0 with rfl | rfl <;> decide
  have r1' : r' ≠ 1 := by rcases hr0' with rfl | rfl <;> decide
  let f : Fin 3 → ℕ → Prop := fun t n => ∃ h : n < G.degree v, (⟨v, ⟨n, h⟩, t⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z
  have fm : ∀ t (j : Fin (G.degree v)), f t j.val ↔ (⟨v, j, t⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z :=
    fun t j => ⟨fun ⟨_, h⟩ => h, fun h => ⟨j.2, h⟩⟩
  obtain ⟨a, b, ha, hb, hab, ca, cb⟩ := cyc_two hm (f r) j1.2 j2.2 ((fm r j1).2 f1)
    (fun h => f2 ((fm r j2).1 h))
  let A : Fin (G.degree v) := ⟨a, ha⟩
  let B : Fin (G.degree v) := ⟨b, hb⟩
  let rg : Fin 3 → Fin (G.degree v) → Sym2 ((Σ zZv : _, Fin (G.degree zZv) × Fin 3)) := fun t j =>
    s(⟨v, j, t⟩, ⟨v, ⟨(if j + 1 = ((G.degree v)) then 0 else j + 1), csucc_lt j.2⟩, t⟩)
  have rgc : ∀ t, (t = 0 ∨ t = 2) → ∀ j : Fin (G.degree v),
      ¬ (f t j.val ↔ f t ((if j.val + 1 = ((G.degree v)) then 0 else j.val + 1))) → rg t j ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} := by
    intro t ht j hj
    refine cross (adj_ring j t ht (by omega)) (fun h => hj ?_)
    rw [fm t j, h]
    exact ⟨fun h => ⟨csucc_lt j.2, h⟩, fun ⟨_, h⟩ => h⟩
  have rgi : ∀ t j, (∀ zZx ∈ ((rg t j)), zZx.1 = v) := fun t j => inside_mk rfl rfl
  have e12 : rg r A ≠ rg r B := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hab (congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.2.1.val) h1)
    · have e1 : a = (if b + 1 = ((G.degree v)) then 0 else b + 1) := congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.2.1.val) h1
      have e2 : (if a + 1 = ((G.degree v)) then 0 else a + 1) = b := congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.2.1.val) h2
      exact csucc_csucc_ne hm hb (by rw [← e1]; exact e2)
  have tagne : ∀ {t t' : Fin 3} (j j' : Fin (G.degree v)) (y : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)), t ≠ t' →
      s((⟨v, j', t'⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)), y) ≠ rg t j :=
    fun j j' y htt => ne_of_tag (Ne.symm htt) (Ne.symm htt)
  by_cases hs : ∃ j : Fin (G.degree v), ¬ ((⟨v, j, r⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z ↔ (⟨v, j, 1⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z)
  · obtain ⟨j, hj⟩ := hs
    refine ⟨rg r A, rg r B, s(⟨v, j, 1⟩, ⟨v, j, r⟩), rgc r hr0 A ca, rgc r hr0 B cb,
      cross (adj_spoke j r hr0) (fun h => hj h.symm), e12, (tagne A j _ r1).symm,
      (tagne B j _ r1).symm, rgi r A, rgi r B, inside_mk rfl rfl⟩
  push Not at hs
  by_cases hs' : ∃ j : Fin (G.degree v), ¬ ((⟨v, j, 1⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z ↔ (⟨v, j, r'⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z)
  · obtain ⟨j, hj⟩ := hs'
    refine ⟨rg r A, rg r B, s(⟨v, j, 1⟩, ⟨v, j, r'⟩), rgc r hr0 A ca, rgc r hr0 B cb,
      cross (adj_spoke j r' hr0') hj, e12, (tagne A j _ r1).symm,
      (tagne B j _ r1).symm, rgi r A, rgi r B, inside_mk rfl rfl⟩
  push Not at hs'
  have same : ∀ n, f r' n ↔ f r n := by
    intro n
    constructor
    · rintro ⟨h, hz⟩; exact ⟨h, (hs ⟨n, h⟩).2 ((hs' ⟨n, h⟩).2 hz)⟩
    · rintro ⟨h, hz⟩; exact ⟨h, (hs' ⟨n, h⟩).1 ((hs ⟨n, h⟩).1 hz)⟩
  have ca' : ¬ (f r' A.val ↔ f r' ((if A.val + 1 = ((G.degree v)) then 0 else A.val + 1))) := by
    rw [same, same]; exact ca
  refine ⟨rg r A, rg r B, rg r' A, rgc r hr0 A ca, rgc r hr0 B cb, rgc r' hr0' A ca', e12,
    ?_, ?_, rgi r A, rgi r B, rgi r' A⟩
  · exact ne_of_tag hrr hrr
  · exact ne_of_tag hrr hrr

end Gad6
end Q36

namespace Q36
open SimpleGraph
section Gad7
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma Three.compl {v : V} {Z : Set ((Σ zZv : _, Fin (G.degree zZv) × Fin 3))} (h : (∃ zZe1 zZe2 zZe3, zZe1 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Zᶜ : Set _) ∧ zZy ∉ (Zᶜ : Set _)} ∧ zZe2 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Zᶜ : Set _) ∧ zZy ∉ (Zᶜ : Set _)} ∧ zZe3 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Zᶜ : Set _) ∧ zZy ∉ (Zᶜ : Set _)} ∧ zZe1 ≠ zZe2 ∧ zZe1 ≠ zZe3 ∧ zZe2 ≠ zZe3 ∧ (∀ zZx ∈ zZe1, zZx.1 = v) ∧ (∀ zZx ∈ zZe2, zZx.1 = v) ∧ (∀ zZx ∈ zZe3, zZx.1 = v))) : (∃ zZe1 zZe2 zZe3, zZe1 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ∧ zZe2 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ∧ zZe3 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ∧ zZe1 ≠ zZe2 ∧ zZe1 ≠ zZe3 ∧ zZe2 ≠ zZe3 ∧ (∀ zZx ∈ zZe1, zZx.1 = v) ∧ (∀ zZx ∈ zZe2, zZx.1 = v) ∧ (∀ zZx ∈ zZe3, zZx.1 = v)) := by
  rw [cutE_compl] at h; exact h

lemma all_in_case {v : V} (Z : Set ((Σ zZv : _, Fin (G.degree zZv) × Fin 3))) (hO : ∀ j, (⟨v, j, 0⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z)
    (hI : ∀ j, (⟨v, j, 2⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z) (hout : ∃ j t, (⟨v, j, t⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z) :
    (∃ zZe1 zZe2 zZe3, zZe1 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ∧ zZe2 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ∧ zZe3 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ∧ zZe1 ≠ zZe2 ∧ zZe1 ≠ zZe3 ∧ zZe2 ≠ zZe3 ∧ (∀ zZx ∈ zZe1, zZx.1 = v) ∧ (∀ zZx ∈ zZe2, zZx.1 = v) ∧ (∀ zZx ∈ zZe3, zZx.1 = v)) ∨ ∃ j, ∀ j' t, (⟨v, j', t⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z ↔ (j' = j ∧ t = 1) := by
  obtain ⟨j, t, hjt⟩ := hout
  have ht : t = 1 := by
    fin_cases t
    · exact absurd (hO j) hjt
    · rfl
    · exact absurd (hI j) hjt
  subst ht
  by_cases two : ∃ j', j' ≠ j ∧ (⟨v, j', 1⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z
  · obtain ⟨j', hne, hj'⟩ := two
    have hjj : j.val ≠ j'.val := fun h => hne (Fin.ext h).symm
    left
    refine ⟨s(⟨v, j, 0⟩, ⟨v, j, 1⟩), s(⟨v, j, 2⟩, ⟨v, j, 1⟩), s(⟨v, j', 0⟩, ⟨v, j', 1⟩),
      cross (adj_spoke j 0 (Or.inl rfl)).symm (fun h => hjt (h.1 (hO j))),
      cross (adj_spoke j 2 (Or.inr rfl)).symm (fun h => hjt (h.1 (hI j))),
      cross (adj_spoke j' 0 (Or.inl rfl)).symm (fun h => hj' (h.1 (hO j'))),
      ne_of_tag (by simp) (by simp), ne_of_idx hjj hjj, ne_of_idx hjj hjj,
      inside_mk rfl rfl, inside_mk rfl rfl, inside_mk rfl rfl⟩
  · push Not at two
    right
    refine ⟨j, fun j' t => ?_⟩
    fin_cases t
    · exact ⟨fun h => absurd (hO j') h, fun h => absurd h.2 (by decide)⟩
    · exact ⟨fun h => ⟨by by_contra hn; exact h (two j' hn), rfl⟩,
        fun ⟨h, _⟩ => by subst h; exact hjt⟩
    · exact ⟨fun h => absurd (hI j') h, fun h => absurd h.2 (by decide)⟩

lemma mixed_case {v : V} (hm : 3 ≤ G.degree v) (Z : Set ((Σ zZv : _, Fin (G.degree zZv) × Fin 3)))
    (hO : ∀ j, (⟨v, j, 0⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z) (hI : ∀ j, (⟨v, j, 2⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z) : (∃ zZe1 zZe2 zZe3, zZe1 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ∧ zZe2 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ∧ zZe3 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ∧ zZe1 ≠ zZe2 ∧ zZe1 ≠ zZe3 ∧ zZe2 ≠ zZe3 ∧ (∀ zZx ∈ zZe1, zZx.1 = v) ∧ (∀ zZx ∈ zZe2, zZx.1 = v) ∧ (∀ zZx ∈ zZe3, zZx.1 = v)) := by
  have sp : ∀ j : Fin (G.degree v), ∃ e ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}, (∀ zZx ∈ e, zZx.1 = v) ∧
      ∀ x ∈ e, x.2.1.val = j.val := by
    intro j
    by_cases hp : (⟨v, j, 1⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z
    · refine ⟨s(⟨v, j, 1⟩, ⟨v, j, 2⟩), cross (adj_spoke j 2 (Or.inr rfl))
        (fun h => hI j (h.1 hp)), inside_mk rfl rfl, ?_⟩
      intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rfl
    · refine ⟨s(⟨v, j, 1⟩, ⟨v, j, 0⟩), cross (adj_spoke j 0 (Or.inl rfl))
        (fun h => hp (h.2 (hO j))), inside_mk rfl rfl, ?_⟩
      intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rfl
  obtain ⟨e0, c0, i0, x0⟩ := sp ⟨0, by omega⟩
  obtain ⟨e1, c1, i1, x1⟩ := sp ⟨1, by omega⟩
  obtain ⟨e2, c2, i2, x2⟩ := sp ⟨2, by omega⟩
  have dd : ∀ {e e' : Sym2 ((Σ zZv : _, Fin (G.degree zZv) × Fin 3))} {a b : ℕ}, (∀ x ∈ e, x.2.1.val = a) →
      (∀ x ∈ e', x.2.1.val = b) → a ≠ b → e ≠ e' := by
    intro e e' a b ha hb hab h
    subst h
    exact hab ((ha _ (Sym2.out_fst_mem e)).symm.trans (hb _ (Sym2.out_fst_mem e)))
  exact ⟨e0, e1, e2, c0, c1, c2, dd x0 x1 (by simp), dd x0 x2 (by simp),
    dd x1 x2 (by simp), i0, i1, i2⟩

theorem gadget_split {v : V} (hm : 3 ≤ G.degree v) (Z : Set ((Σ zZv : _, Fin (G.degree zZv) × Fin 3)))
    (hin : ∃ j t, (⟨v, j, t⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z) (hout : ∃ j t, (⟨v, j, t⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z) :
    (∃ zZe1 zZe2 zZe3, zZe1 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ∧ zZe2 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ∧ zZe3 ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} ∧ zZe1 ≠ zZe2 ∧ zZe1 ≠ zZe3 ∧ zZe2 ≠ zZe3 ∧ (∀ zZx ∈ zZe1, zZx.1 = v) ∧ (∀ zZx ∈ zZe2, zZx.1 = v) ∧ (∀ zZx ∈ zZe3, zZx.1 = v)) ∨ (∃ j, ∀ j' t, (⟨v, j', t⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z ↔ (j' = j ∧ t = 1)) ∨
      (∃ j, ∀ j' t, (⟨v, j', t⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z ↔ (j' = j ∧ t = 1)) := by
  by_cases R0 : ∃ j1 j2, (⟨v, j1, 0⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z ∧ (⟨v, j2, 0⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z
  · obtain ⟨j1, j2, h1, h2⟩ := R0
    exact Or.inl (ring_case hm Z 0 2 (Or.inl ⟨rfl, rfl⟩) h1 h2)
  by_cases R0' : ∃ j1 j2, (⟨v, j1, 0⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z ∧ (⟨v, j2, 0⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z
  · obtain ⟨j1, j2, h1, h2⟩ := R0'
    exact Or.inl (Three.compl (ring_case hm Zᶜ 0 2 (Or.inl ⟨rfl, rfl⟩) h1 (by simpa using h2)))
  by_cases R2 : ∃ j1 j2, (⟨v, j1, 2⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z ∧ (⟨v, j2, 2⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z
  · obtain ⟨j1, j2, h1, h2⟩ := R2
    exact Or.inl (ring_case hm Z 2 0 (Or.inr ⟨rfl, rfl⟩) h1 h2)
  by_cases R2' : ∃ j1 j2, (⟨v, j1, 2⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z ∧ (⟨v, j2, 2⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z
  · obtain ⟨j1, j2, h1, h2⟩ := R2'
    exact Or.inl (Three.compl (ring_case hm Zᶜ 2 0 (Or.inr ⟨rfl, rfl⟩) h1 (by simpa using h2)))
  push Not at R0 R0' R2 R2'
  let j0 : Fin (G.degree v) := ⟨0, by omega⟩
  by_cases o : (⟨v, j0, 0⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z <;> by_cases i : (⟨v, j0, 2⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z
  · rcases all_in_case Z (fun j => R0 j0 j o) (fun j => R2 j0 j i) hout with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact Or.inl (mixed_case hm Z (fun j => R0 j0 j o) (fun j h => i (R2 j j0 h)))
  · exact Or.inl (Three.compl (mixed_case hm Zᶜ (fun j h => o (R0 j j0 h))
      (fun j h => h (R2 j0 j i))))
  · obtain ⟨j, t, hjt⟩ := hin
    rcases all_in_case Zᶜ (fun j h => o (R0 j j0 h)) (fun j h => i (R2 j j0 h))
      ⟨j, t, by simpa using hjt⟩ with h | ⟨j, h⟩
    · exact Or.inl (Three.compl h)
    · exact Or.inr (Or.inl ⟨j, fun j' t => by simpa using h j' t⟩)

end Gad7
end Q36

namespace Q36
open SimpleGraph
section Gad8
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma port_adj {v : V} {j : Fin (G.degree v)} {k : Fin (G.degree (((G.neighborFinset v).toList[j.val]'(by simpa [card_neighborFinset_eq_degree] using j.2))))}
    (hk : ((G.neighborFinset ((((G.neighborFinset v).toList[j.val]'(by simpa [card_neighborFinset_eq_degree] using j.2))))).toList[k.val]'(by simpa [card_neighborFinset_eq_degree] using k.2)) = v) {y : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)} (h : ((Classical.choose G1_ex G)).Adj ⟨v, j, 1⟩ y) :
    y = ⟨v, j, 0⟩ ∨ y = ⟨v, j, 2⟩ ∨ y = ⟨((G.neighborFinset v).toList[j.val]'(by simpa [card_neighborFinset_eq_degree] using j.2)), k, 1⟩ := by
  rw [G1_adj] at h
  obtain ⟨w, k', s⟩ := y
  rcases h with ⟨hne, h | h⟩
  · skip
    simp only at h
    rcases h with ⟨hw', h⟩ | ⟨-, hs, e1, e2⟩
    · subst hw'
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨e, -, hs | hs⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · left; exact sig_eq e.symm (by simp only; rw [hs])
      · right; left; exact sig_eq e.symm (by simp only; rw [hs])
    · right; right
      subst e1
      have : k' = k := nb_inj (e2.trans hk.symm)
      subst this
      rw [hs]
  · skip
    simp only at h
    rcases h with ⟨hw', h⟩ | ⟨hs, -, e1, e2⟩
    · subst hw'
      rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h | h⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · right; right
      subst e2
      have : k' = k := nb_inj (e1.trans hk.symm)
      subst this
      rw [hs]


lemma split_compl (Z : Set ((Σ zZv : _, Fin (G.degree zZv) × Fin 3))) (v : V) : ((∃ zZj zZt, (⟨v, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Zᶜ) ∧ ∃ zZj zZt, (⟨v, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Zᶜ) ↔ ((∃ zZj zZt, (⟨v, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z) ∧ ∃ zZj zZt, (⟨v, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z) := by
  skip; simp only [Set.mem_compl_iff, not_not]; exact And.comm

lemma single_in {v : V} {j : Fin (G.degree v)} (Z : Set ((Σ zZv : _, Fin (G.degree zZv) × Fin 3)))
    (hZ : ∀ j' t, (⟨v, j', t⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z ↔ (j' = j ∧ t = 1))
    (ih : (Z \ {⟨v, j, 1⟩}).Nonempty → (3 : ℕ∞) ≤ ({zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (((Z \ {⟨v, j, 1⟩})) : Set _) ∧ zZy ∉ (((Z \ {⟨v, j, 1⟩})) : Set _)}).encard) :
    (3 : ℕ∞) ≤ ({zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard := by
  obtain ⟨k, hk⟩ := exists_nb (adj_nb v j).symm
  have hw : ((G.neighborFinset v).toList[j.val]'(by simpa [card_neighborFinset_eq_degree] using j.2)) ≠ v := (G.ne_of_adj (adj_nb v j)).symm
  set p : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) := ⟨v, j, 1⟩ with hp
  set o : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) := ⟨v, j, 0⟩
  set i : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) := ⟨v, j, 2⟩
  set q : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) := ⟨((G.neighborFinset v).toList[j.val]'(by simpa [card_neighborFinset_eq_degree] using j.2)), k, 1⟩
  have pZ : p ∈ Z := (hZ j 1).2 ⟨rfl, rfl⟩
  have oZ : o ∉ Z := fun h => absurd ((hZ j 0).1 h).2 (by decide)
  have iZ : i ∉ Z := fun h => absurd ((hZ j 2).1 h).2 (by decide)
  have qp : q ≠ p := fun e => hw (congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.1) e)
  have c1 : s(o, p) ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} :=
    cross (adj_spoke j 0 (Or.inl rfl)).symm (fun h => oZ (h.2 pZ))
  have c2 : s(i, p) ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} :=
    cross (adj_spoke j 2 (Or.inr rfl)).symm (fun h => iZ (h.2 pZ))
  have d12 : s(o, p) ≠ s(i, p) := ne_of_tag (by simp [o, i]) (by simp [o, p])
  by_cases hne : (Z \ {p}).Nonempty
  · obtain ⟨e, he, hep⟩ := exists_ne_of_three_le (ih hne) s(p, q)
    obtain ⟨hadj, x, y, rfl, hx, hy⟩ := he
    have xp : x ≠ p := fun h => hx.2 h
    have yp : y ≠ p := by
      intro h
      have ha : ((Classical.choose G1_ex G)).Adj p x := by
        have := ((Classical.choose G1_ex G)).mem_edgeSet.mp hadj; rw [h] at this; exact this.symm
      rcases port_adj hk ha with h' | h' | h'
      · exact oZ (by have := hx.1; rw [h'] at this; exact this)
      · exact iZ (by have := hx.1; rw [h'] at this; exact this)
      · exact hep (by rw [h, h', Sym2.eq_swap])
    have yZ : y ∉ Z := fun h => hy ⟨h, yp⟩
    have c3 : s(x, y) ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} := mem_cutE hadj hx.1 yZ
    have nop : ∀ z, s(x, y) ≠ s(z, p) := by
      intro z h
      have : p ∈ s(x, y) := h ▸ Sym2.mem_mk_right z p
      rcases Sym2.mem_iff.mp this with h | h
      · exact xp h.symm
      · exact yp h.symm
    exact three_le_encard d12 (nop o).symm (nop i).symm c1 c2 c3
  · have qZ : q ∉ Z := by
      intro h; exact hne ⟨q, h, qp⟩
    have c3 : s(p, q) ∈ {zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)} := mem_cutE (adj_ext rfl hk) pZ qZ
    have d13 : s(o, p) ≠ s(p, q) := ne_of_tag (by simp [o, p]) (by simp [o, q])
    have d23 : s(i, p) ≠ s(p, q) := ne_of_tag (by simp [i, p]) (by simp [i, q])
    exact three_le_encard d12 d13 d23 c1 c2 c3

lemma split_lt {v : V} {j : Fin (G.degree v)} (Z : Set ((Σ zZv : _, Fin (G.degree zZv) × Fin 3)))
    (hZ : ∀ j' t, (⟨v, j', t⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z ↔ (j' = j ∧ t = 1)) :
    {u | ((∃ zZj zZt, (⟨u, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ ((Z \ {⟨v, j, 1⟩}))) ∧ ∃ zZj zZt, (⟨u, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ ((Z \ {⟨v, j, 1⟩})))}.ncard < {u | ((∃ zZj zZt, (⟨u, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z) ∧ ∃ zZj zZt, (⟨u, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z)}.ncard := by
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  refine ⟨fun u hu => ?_, fun hsub => ?_⟩
  · by_cases huv : u = v
    · subst huv
      obtain ⟨⟨j', t, h1, h2⟩, -⟩ := hu
      obtain ⟨rfl, rfl⟩ := (hZ j' t).1 h1
      exact absurd rfl h2
    · have key : ∀ (j' : Fin (G.degree u)) t, (⟨u, j', t⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z \ {⟨v, j, 1⟩} ↔
          (⟨u, j', t⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z := by
        intro j' t
        refine ⟨fun h => h.1, fun h => ⟨h, fun e => huv ?_⟩⟩
        exact congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.1) e
      obtain ⟨⟨j1, t1, h1⟩, ⟨j2, t2, h2⟩⟩ := hu
      exact ⟨⟨j1, t1, (key j1 t1).1 h1⟩, ⟨j2, t2, fun h => h2 ((key j2 t2).2 h)⟩⟩
  · have hv : v ∈ {u | ((∃ zZj zZt, (⟨u, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z) ∧ ∃ zZj zZt, (⟨u, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z)} :=
      ⟨⟨j, 1, (hZ j 1).2 ⟨rfl, rfl⟩⟩, ⟨j, 0, fun h => absurd ((hZ j 0).1 h).2 (by decide)⟩⟩
    obtain ⟨⟨j', t, h1, h2⟩, -⟩ := hsub hv
    obtain ⟨rfl, rfl⟩ := (hZ j' t).1 h1
    exact absurd rfl h2

end Gad8
end Q36

namespace Q36
open SimpleGraph
section Gad9
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma unsplit_case (hG : G.IsEdgeConnected 3) (Z : Set ((Σ zZv : _, Fin (G.degree zZv) × Fin 3))) (hne : Z.Nonempty)
    (hco : Zᶜ.Nonempty) (hs : ∀ v, ¬ ((∃ zZj zZt, (⟨v, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z) ∧ ∃ zZj zZt, (⟨v, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z)) : (3 : ℕ∞) ≤ ({zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard := by
  let Y : Set V := {v | ∃ j t, (⟨v, j, t⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z}
  have allin : ∀ v ∈ Y, ∀ j t, (⟨v, j, t⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z := by
    intro v hv j t
    by_contra h
    exact hs v ⟨hv, j, t, h⟩
  have allout : ∀ v ∉ Y, ∀ j t, (⟨v, j, t⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z := fun v hv j t h => hv ⟨j, t, h⟩
  obtain ⟨⟨a, ja, ta⟩, ha⟩ := hne
  obtain ⟨⟨b, jb, tb⟩, hb⟩ := hco
  have hY : Y.Nonempty := ⟨a, ja, ta, ha⟩
  have hYc : Yᶜ.Nonempty := ⟨b, fun h => hb (allin b h jb tb)⟩
  have h3 := (isEdgeConnected_iff_cut.mp hG) Y hY hYc
  refine h3.trans ((Set.encard_le_encard ?_).trans
    (Set.encard_image_le (Sym2.map Sigma.fst) ({zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)})))
  rintro _ ⟨hadj, v, w, rfl, hv, hw⟩
  obtain ⟨j, hj⟩ := exists_nb (G.mem_edgeSet.mp hadj)
  obtain ⟨k, hk⟩ := exists_nb (G.mem_edgeSet.mp hadj).symm
  refine ⟨s(⟨v, j, 1⟩, ⟨w, k, 1⟩), mem_cutE (adj_ext hj hk) (allin v hv j 1)
    (allout w hw k 1), ?_⟩
  simp

theorem G1_ec (hm : ∀ v, 3 ≤ G.degree v) (hG : G.IsEdgeConnected 3) :
    ((Classical.choose G1_ex G)).IsEdgeConnected 3 := by
  rw [isEdgeConnected_iff_cut]
  suffices H : ∀ n, ∀ Z : Set ((Σ zZv : _, Fin (G.degree zZv) × Fin 3)), {u | ((∃ zZj zZt, (⟨u, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z) ∧ ∃ zZj zZt, (⟨u, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z)}.ncard = n → Z.Nonempty → Zᶜ.Nonempty →
      (3 : ℕ∞) ≤ ({zZe | zZe ∈ (((Classical.choose G1_ex G))).edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (Z : Set _) ∧ zZy ∉ (Z : Set _)}).encard from fun Z h1 h2 => H _ Z rfl h1 h2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Z hn hne hco
  by_cases hs : ∃ v, ((∃ zZj zZt, (⟨v, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Z) ∧ ∃ zZj zZt, (⟨v, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Z)
  · obtain ⟨v, hin, hout⟩ := hs
    rcases gadget_split (hm v) Z hin hout with
      ⟨e1, e2, e3, c1, c2, c3, d12, d13, d23, -⟩ | ⟨j, hZ⟩ | ⟨j, hZ⟩
    · exact three_le_encard d12 d13 d23 c1 c2 c3
    · refine single_in Z hZ (fun hne' => ?_)
      refine ih _ (hn ▸ split_lt Z hZ) _ rfl hne' ⟨⟨v, j, 1⟩, fun h => h.2 rfl⟩
    · have hZ' : ∀ j' t, (⟨v, j', t⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Zᶜ ↔ (j' = j ∧ t = 1) := hZ
      rw [← cutE_compl]
      refine single_in Zᶜ hZ' (fun hne' => ?_)
      have hm' : {u | ((∃ zZj zZt, (⟨u, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∈ Zᶜ) ∧ ∃ zZj zZt, (⟨u, zZj, zZt⟩ : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ∉ Zᶜ)}.ncard = n := by
        rw [← hn]; congr 1; ext u; exact split_compl Z u
      refine ih _ (hm' ▸ split_lt Zᶜ hZ') _ rfl hne' ⟨⟨v, j, 1⟩, fun h => h.2 rfl⟩
  · exact unsplit_case hG Z hne hco (fun v hv => hs ⟨v, hv⟩)

end Gad9
end Q36

namespace Q36
open SimpleGraph
section Gad10
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma ext_form {x y : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)} (h : ((Classical.choose G1_ex G)).Adj x y) (hne : x.1 ≠ y.1) :
    x.2.2 = 1 ∧ y.2.2 = 1 ∧ ((G.neighborFinset x.1).toList[x.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using x.2.1.2)) = y.1 ∧ ((G.neighborFinset y.1).toList[y.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using y.2.1.2)) = x.1 := by
  rw [G1_adj] at h
  rcases h with ⟨-, h | h⟩
  · rcases h with ⟨e, -⟩ | h
    · exact absurd e hne
    · exact h
  · rcases h with ⟨e, -⟩ | ⟨h1, h2, h3, h4⟩
    · exact absurd e.symm hne
    · exact ⟨h2, h1, h4, h3⟩

lemma G1_adj_fst {x y : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)} (h : ((Classical.choose G1_ex G)).Adj x y) (hne : x.1 ≠ y.1) : G.Adj x.1 y.1 := by
  have := (ext_form h hne).2.2.1
  rw [← this]; exact adj_nb _ _

lemma port_eq {x x' : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)} (h1 : x.1 = x'.1) (t : x.2.2 = 1) (t' : x'.2.2 = 1)
    (hn : ((G.neighborFinset x.1).toList[x.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using x.2.1.2)) = ((G.neighborFinset x'.1).toList[x'.2.1.val]'(by simpa [card_neighborFinset_eq_degree] using x'.2.1.2))) : x = x' := by
  obtain ⟨v, j, s⟩ := x
  obtain ⟨v', j', s'⟩ := x'
  simp only at h1 t t' hn
  subst h1
  have := nb_inj hn
  subst this
  rw [t, t']


lemma ext_inj {e e' : Sym2 ((Σ zZv : _, Fin (G.degree zZv) × Fin 3))} (he : (∃ zZx zZy, e = s(zZx, zZy) ∧ ((Classical.choose G1_ex G)).Adj zZx zZy ∧ zZx.1 ≠ zZy.1)) (he' : (∃ zZx zZy, e' = s(zZx, zZy) ∧ ((Classical.choose G1_ex G)).Adj zZx zZy ∧ zZx.1 ≠ zZy.1))
    (h : Sym2.map Sigma.fst e = Sym2.map Sigma.fst e') : e = e' := by
  obtain ⟨x, y, rfl, a, n⟩ := he
  obtain ⟨x', y', rfl, a', n'⟩ := he'
  obtain ⟨tx, ty, nx, ny⟩ := ext_form a n
  obtain ⟨tx', ty', nx', ny'⟩ := ext_form a' n'
  simp only [Sym2.map_pair_eq, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [port_eq h1 tx tx' (by rw [nx, nx', h2]), port_eq h2 ty ty' (by rw [ny, ny', h1])]
  · rw [port_eq h1 tx ty' (by rw [nx, ny', h2]), port_eq h2 ty tx' (by rw [ny, nx', h1]),
      Sym2.eq_swap]

lemma proj_spec {x y : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)} (p : ((Classical.choose G1_ex G)).Walk x y) : ∃ (q : G.Walk x.1 y.1) (L : List (Sym2 ((Σ zZv : _, Fin (G.degree zZv) × Fin 3)))),
    L.Sublist p.edges ∧ (∀ e ∈ L, (∃ zZx zZy, e = s(zZx, zZy) ∧ ((Classical.choose G1_ex G)).Adj zZx zZy ∧ zZx.1 ≠ zZy.1)) ∧ q.edges = L.map (Sym2.map Sigma.fst) := by
  induction p with
  | nil => exact ⟨.nil, [], List.nil_sublist _, by simp, by simp⟩
  | @cons a z b h p ih =>
    obtain ⟨q, L, hs, he, hp⟩ := ih
    by_cases hxz : a.1 = z.1
    · refine ⟨q.copy hxz.symm rfl, L, hs.trans (by simp), he, ?_⟩
      simp only [Walk.edges_copy]
      exact hp
    · refine ⟨.cons (G1_adj_fst h hxz) q, s(a, z) :: L, by simpa using hs, ?_, ?_⟩
      · intro e he'
        rcases List.mem_cons.mp he' with rfl | h'
        · exact ⟨a, z, rfl, h, hxz⟩
        · exact he e h'
      · simp only [Walk.edges_cons, List.map_cons, Sym2.map_pair_eq]
        rw [hp]

end Gad10
end Q36

namespace Q36
open SimpleGraph
section Gad11
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma three_le_degree (hG : G.IsEdgeConnected 3) (v u : V) (hvu : u ≠ v) :
    3 ≤ G.degree v := by
  have h := (isEdgeConnected_iff_cut.mp hG) {v} ⟨v, rfl⟩ ⟨u, hvu⟩
  have hs : {zZe | zZe ∈ G.edgeSet ∧ ∃ zZx zZy, zZe = s(zZx, zZy) ∧ zZx ∈ (({v}) : Set _) ∧ zZy ∉ (({v}) : Set _)} ⊆ (G.incidenceFinset v : Set (Sym2 V)) := by
    rintro _ ⟨he, x, y, rfl, hx, -⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [Finset.mem_coe, mem_incidenceFinset]
    exact ⟨he, Sym2.mem_mk_left _ _⟩
  have := h.trans ((Set.encard_le_encard hs).trans_eq (Set.encard_coe_eq_coe_finsetCard _))
  rw [card_incidenceFinset_eq_degree] at this
  exact_mod_cast this

lemma project_link {a b c d : (Σ zZv : _, Fin (G.degree zZv) × Fin 3)} (h : (∃ (zZP : (((Classical.choose G1_ex G))).Walk a b) (zZQ : (((Classical.choose G1_ex G))).Walk b c) (zZR : (((Classical.choose G1_ex G))).Walk c d), (zZP.edges ++ zZQ.edges ++ zZR.edges).Nodup ∧ (∀ zZv ∈ zZP.support, zZv ∉ ((∅) : Set _)) ∧ (∀ zZv ∈ zZQ.support, zZv ∉ ((∅) : Set _)) ∧ ∀ zZv ∈ zZR.support, zZv ∉ ((∅) : Set _))) :
    ∃ (P1 : G.Walk a.1 b.1) (P2 : G.Walk b.1 c.1) (P3 : G.Walk c.1 d.1),
      P1.IsTrail ∧ P2.IsTrail ∧ P3.IsTrail ∧ (∀ e ∈ P1.edges, e ∉ P2.edges) ∧
      (∀ e ∈ P1.edges, e ∉ P3.edges) ∧ (∀ e ∈ P2.edges, e ∉ P3.edges) := by
  obtain ⟨P, Q, R, hn, -⟩ := h
  obtain ⟨P', L1, s1, e1, h1⟩ := proj_spec P
  obtain ⟨Q', L2, s2, e2, h2⟩ := proj_spec Q
  obtain ⟨R', Lq3, s3, e3, h3⟩ := proj_spec R
  have hn' : (L1 ++ L2 ++ Lq3).Nodup := hn.sublist ((s1.append s2).append s3)
  have hm : ((L1 ++ L2 ++ Lq3).map (Sym2.map Sigma.fst)).Nodup := by
    refine hn'.map_on (fun x hx y hy hxy => ext_inj ?_ ?_ hxy)
    · simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      exacts [e1 x hx, e2 x hx, e3 x hx]
    · simp only [List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      exacts [e1 y hy, e2 y hy, e3 y hy]
  rw [List.map_append, List.map_append, ← h1, ← h2, ← h3, nodup3_iff] at hm
  obtain ⟨n1, n2, n3, d12, d13, d23⟩ := hm
  exact ⟨P', Q', R', ⟨n1⟩, ⟨n2⟩, ⟨n3⟩, d12, d13, d23⟩

end Gad11

theorem S3_holds : (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsEdgeConnected 3 → ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → ∃ (P1 : G.Walk a b) (P2 : G.Walk b c) (P3 : G.Walk c d), P1.IsTrail ∧ P2.IsTrail ∧ P3.IsTrail ∧ (∀ e ∈ P1.edges, e ∉ P2.edges) ∧ (∀ e ∈ P1.edges, e ∉ P3.edges) ∧ (∀ e ∈ P2.edges, e ∉ P3.edges)) := by
  intro n G hG a b c d hab hac had hbc hbd hcd
  classical
  have hm : ∀ v, 3 ≤ G.degree v := by
    intro v
    by_cases hva : v = a
    · exact three_le_degree hG v b (by rw [hva]; exact Ne.symm hab)
    · exact three_le_degree hG v a (Ne.symm hva)
  have cub := G1_cubic (G := G) hm
  have ec := G1_ec hm hG
  have pos : ∀ v, 0 < G.degree v := fun v => by have := hm v; omega
  let p : Fin n → (Σ zZv : _, Fin (G.degree zZv) × Fin 3) := fun v => ⟨v, ⟨0, pos v⟩, 1⟩
  have pne : ∀ {v w}, v ≠ w → p v ≠ p w := fun h e => h (congrArg (fun x : (Σ zZv : _, Fin (G.degree zZv) × Fin 3) => x.1) e)
  have L := L5_cubic ((Σ zZv : _, Fin (G.degree zZv) × Fin 3)) ((Classical.choose G1_ex G)) cub ec (p a) (p b) (p c) (p d) (pne hab) (pne hac)
    (pne hbc) (pne hbd) (pne hcd)
  exact project_link L

theorem k3_main (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.IsEdgeConnected 3)
    (t : Fin 4 ↪ Fin n) :
    ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support :=
  k3_of_S3 S3_holds n G hG t

end Q36

namespace OMA.R_mo_26890_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (n : ℕ), 7 < n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected 5 → ¬ G.IsEdgeConnected 6 →
      ∀ t : Fin 6 ↪ Fin n,
        ¬ G.Adj (t 0) (t 1) → ¬ G.Adj (t 5) (t 4) →
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support

def H2 : Prop :=
  ∀ (n : ℕ), 7 < n →
    ∀ G : SimpleGraph (Fin n), G.IsEdgeConnected 6 →
      ∀ t : Fin 6 ↪ Fin n,
        ¬ G.Adj (t 0) (t 1) → ¬ G.Adj (t 5) (t 4) →
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsTrail ∧ (List.ofFn t).Sublist p.support

theorem main : H1 → H2 → OMA.R_mo_26890_R1.H2 := by
  intro h1 h2 k n hk hn G hG t a0 a1
  rcases hk with rfl | rfl
  · exact Q36.k3_main n G hG t
  · by_cases h6 : G.IsEdgeConnected 6
    · exact h2 n (by omega) G h6 t a0 a1
    · exact h1 n (by omega) G hG h6 t a0 a1

end OMA.R_mo_26890_R1_H2_R1
