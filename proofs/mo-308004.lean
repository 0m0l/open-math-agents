import OMAStatements.S_mo_308004

namespace OMA.Helper
open OMA.S_mo_308004
open Nat (pair unpair)

def dist (n : ℕ) : ℕ := n.unpair.1 - n.unpair.2 + (n.unpair.2 - n.unpair.1)

lemma dist_zero (a b : ℕ) : dist (pair a b) = 0 ↔ a = b := by
  simp only [dist, Nat.unpair_pair]
  omega

lemma ordinary {f : ℕ → ℕ} (h : Nat.Primrec f) :
    ∃ c : OracleCode, ∀ O n, c.eval O n = Part.some (f n) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Nat.Partrec.of_primrec h)
  exact ⟨.ordinary c, fun O n => by rw [OracleCode.eval, hc]; rfl⟩

lemma comp_eval {O : ℕ → ℕ} {a b : OracleCode} {n x y : ℕ}
    (h : a.eval O n = Part.some x) (g : b.eval O x = Part.some y) :
    (b.comp a).eval O n = Part.some y := by
  simp only [OracleCode.eval, h, Bind.bind]
  exact (Part.bind_some x (b.eval O)).trans g

lemma pair_eval {O : ℕ → ℕ} {a b : OracleCode} {n x y : ℕ}
    (h : a.eval O n = Part.some x) (g : b.eval O n = Part.some y) :
    (a.pair b).eval O n = Part.some (pair x y) := by
  simp [OracleCode.eval, h, g, Seq.seq, Functor.map]

lemma program :
    ∃ c : OracleCode, ∀ (O : ℕ → ℕ) (i x : ℕ),
      (∃ j, (O (pair i j)).unpair.1 = x) →
      ∃ j, (O (pair i j)).unpair.1 = x ∧
        (O (pair i j)).unpair.2 ∈ c.eval O (pair i x) := by
  have hl : Primrec (fun n : ℕ => n.unpair.1) := Primrec.nat_iff.mpr .left
  have hr : Primrec (fun n : ℕ => n.unpair.2) := Primrec.nat_iff.mpr .right
  have hd : Nat.Primrec dist := Primrec.nat_iff.mp
    (Primrec.nat_add.comp (Primrec.nat_sub.comp hl hr) (Primrec.nat_sub.comp hr hl))
  obtain ⟨d, ed⟩ := ordinary hd
  obtain ⟨a, ea⟩ := ordinary (Nat.Primrec.pair (.comp .left .left) .right)
  obtain ⟨b, eb⟩ := ordinary (Nat.Primrec.comp .right .left)
  obtain ⟨l, el⟩ := ordinary Nat.Primrec.left
  obtain ⟨r, er⟩ := ordinary Nat.Primrec.right
  obtain ⟨u, eu⟩ := ordinary Nat.Primrec.id
  let read : OracleCode := .comp .query a
  let test : OracleCode := .comp d (.pair (.comp l read) b)
  refine ⟨.comp r (.comp read (.pair u (.search test))), ?_⟩
  intro O i x hex
  have hread (j : ℕ) : read.eval O (pair (pair i x) j) = Part.some (O (pair i j)) := by
    simp [read, OracleCode.eval, ea]
  have htest (j : ℕ) : test.eval O (pair (pair i x) j) =
      Part.some (dist (pair (O (pair i j)).unpair.1 x)) := by
    have hb := eb O (pair (pair i x) j)
    simp only [Nat.unpair_pair] at hb
    exact comp_eval (pair_eval (comp_eval (hread j) (el O _)) hb) (ed O _)
  have hdom : ((OracleCode.search test).eval O (pair i x)).Dom := by
    simp only [OracleCode.eval]
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, by simp [htest, dist_zero, hj], fun k _ => by simp [htest]⟩
  obtain ⟨j, hj⟩ := Part.dom_iff_mem.mp hdom
  have hj' := hj
  rw [OracleCode.eval] at hj'
  have hspec := Nat.rfind_spec hj'
  refine ⟨j, by simpa [htest, dist_zero] using hspec, ?_⟩
  have he := Part.eq_some_iff.mpr hj
  exact Part.eq_some_iff.mp (comp_eval (comp_eval (pair_eval (eu O _) he) (hread j)) (er O _))

noncomputable section

def row (H : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => H
  | n + 1 => ((@Encodable.decode (ℕ →₀ ℕ) _ n).getD 0 : ℕ →₀ ℕ)

def A (H : ℕ → ℕ) : Table := fun i => row H i.unpair.1

def label (H : ℕ → ℕ) (r k : ℕ) : ℕ :=
  if r = 0 then pair k (H k)
  else if r.unpair.1 = 0 then
    pair k.unpair.1 (if k.unpair.1 < r then k.unpair.2 else 0)
  else pair k (row H (r.unpair.2 + 1) k)

def B (H : ℕ → ℕ) : Table := fun i j =>
  label H i.unpair.1 (if i.unpair.1 = j.unpair.1 then j.unpair.2 else i.unpair.2)

lemma available (H : ℕ → ℕ) (i x : ℕ) : ∃ j, (B H i j).unpair.1 = x := by
  by_cases h : i.unpair.1 = 0
  · exact ⟨pair i.unpair.1 x, by simp [B, label, h]⟩
  by_cases e : i.unpair.1.unpair.1 = 0
  · exact ⟨pair i.unpair.1 (pair x 0), by simp [B, label, h, e]⟩
  · exact ⟨pair i.unpair.1 x, by simp [B, label, h, e]⟩

def Fits (H f : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ x, ∃ k, label H r k = pair x (f x)

lemma fits_row {H f : ℕ → ℕ} {r : ℕ} (h : Fits H f r) :
    ∃ n, f = row H n := by
  by_cases hz : r = 0
  · refine ⟨0, ?_⟩
    funext x
    obtain ⟨k, hk⟩ := h x
    simp [label, hz, Nat.pair_eq_pair] at hk
    exact (by simpa [hk.1, row] using hk.2.symm)
  by_cases he : r.unpair.1 = 0
  · have hs : ∀ a, f a ≠ 0 → a ∈ Finset.range r := by
      intro a ha
      obtain ⟨k, hk⟩ := h a
      simp only [label, if_neg hz, if_pos he, Nat.pair_eq_pair] at hk
      rw [Finset.mem_range]
      by_contra hn
      have := hk.2
      rw [hk.1, if_neg hn] at this
      exact ha this.symm
    refine ⟨Encodable.encode (Finsupp.onFinset _ _ hs) + 1, ?_⟩
    simp [row, Encodable.encodek]
  · refine ⟨r.unpair.2 + 1, ?_⟩
    funext x
    obtain ⟨k, hk⟩ := h x
    simp only [label, if_neg hz, if_neg he, Nat.pair_eq_pair] at hk
    simpa [hk.1] using hk.2.symm

def block : ℕ → ℕ
  | 0 => 0
  | n + 1 => pair 1 n

lemma fits_block {H f : ℕ → ℕ} (n : ℕ) (h : Fits H f (block n)) :
    f = row H n := by
  funext x
  obtain ⟨k, hk⟩ := h x
  cases n with
  | zero =>
    simp [label, block, Nat.pair_eq_pair] at hk
    simpa [hk.1, row] using hk.2.symm
  | succ n =>
    have hn : pair 1 n ≠ 0 := Nat.ne_of_gt (Nat.left_le_pair 1 n)
    simp [label, block, hn, Nat.pair_eq_pair] at hk
    simpa [hk.1] using hk.2.symm

lemma fiber_infinite (T : Table) (f : ℕ → ℕ) (p : Equiv.Perm ℕ) (r : ℕ)
    (h : ∀ i, (p i).unpair.1 = r → T i = f) : Infinite {i // T i = f} := by
  refine Infinite.of_injective
    (fun k : ℕ => (⟨p.symm (pair r k), h _ (by simp)⟩ : {i // T i = f})) ?_
  intro a b hab
  exact (Nat.pair_eq_pair.mp (p.symm.injective (congrArg Subtype.val hab))).2

lemma matching (H : ℕ → ℕ) (T : Table) (p : Equiv.Perm ℕ)
    (h : ∀ i, Fits H (T i) (p i).unpair.1) :
    ∃ q : Equiv.Perm ℕ, ∀ i, A H (q i) = T i := by
  classical
  have he (f : ℕ → ℕ) : Nonempty ({i // T i = f} ≃ {i // A H i = f}) := by
    by_cases hf : ∃ n, f = row H n
    · obtain ⟨n, rfl⟩ := hf
      have := fiber_infinite T (row H n) p (block n) (fun i hi =>
        fits_block n (hi ▸ h i))
      have := fiber_infinite (A H) (row H n) (Equiv.refl ℕ) n
        (fun i hi => congrArg (row H) hi)
      infer_instance
    · have : IsEmpty {i // T i = f} := ⟨fun i =>
        hf (i.property ▸ fits_row (h i.val))⟩
      have : IsEmpty {i // A H i = f} := ⟨fun i => hf ⟨_, i.property.symm⟩⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
  exact ⟨Equiv.ofFiberEquiv (fun f => (he f).some), Equiv.ofFiberEquiv_map _⟩

lemma strong (H : ℕ → ℕ) : StronglyReducible (A H) (B H) := by
  obtain ⟨c, hc⟩ := program
  refine ⟨c, fun p => ?_⟩
  let O := fun n : ℕ => B H (p n.unpair.1) (p n.unpair.2)
  have ex (i x : ℕ) : ∃ j, (O (pair i j)).unpair.1 = x := by
    obtain ⟨j, hj⟩ := available H (p i) x
    exact ⟨p.symm j, by simpa [O] using hj⟩
  choose j hj hm using fun i x => hc O i x (ex i x)
  let T : Table := fun i x => (O (pair i (j i x))).unpair.2
  have h (i : ℕ) : Fits H (T i) (p i).unpair.1 := by
    intro x
    have hh := Nat.pair_unpair (O (pair i (j i x)))
    rw [hj i x] at hh
    unfold T
    rw [hh]
    simp only [O, Nat.unpair_pair, B]
    exact ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := matching H T p h
  exact ⟨q, fun i x => by rw [hq]; exact hm i x⟩

def move (H : ℕ → ℕ) (s i : ℕ) : ℕ :=
  if i.unpair.1 = 0 then pair s (pair i.unpair.2 (H i.unpair.2)) else i

lemma same_block (H : ℕ → ℕ) {s i j : ℕ} (hi : i < s) (hj : j < s) :
    (move H s i).unpair.1 = (move H s j).unpair.1 ↔ i.unpair.1 = j.unpair.1 := by
  have h₁ := Nat.unpair_left_le i
  have h₂ := Nat.unpair_left_le j
  unfold move
  split_ifs <;> simp only [Nat.unpair_pair, true_iff] <;> omega

lemma same_id (H : ℕ → ℕ) {s i j : ℕ} (hi : i < s) (hj : j < s) :
    move H s i = move H s j ↔ i = j := by
  refine ⟨fun h => ?_, congrArg _⟩
  have e := (same_block H hi hj).mp (congrArg (fun n : ℕ => n.unpair.1) h)
  by_cases hz : j.unpair.1 = 0
  · simp only [move, if_pos hz, if_pos (e.trans hz), Nat.pair_eq_pair] at h
    exact (Nat.pair_unpair i).symm.trans
      ((congrArg₂ pair e h.2.1).trans (Nat.pair_unpair j))
  · simpa [move, e, hz] using h

lemma same_label (H G : ℕ → ℕ) {s i : ℕ} (hs : s.unpair.1 = 0) (hi : i < s) :
    label G (move H s i).unpair.1 (move H s i).unpair.2 =
    label H i.unpair.1 i.unpair.2 := by
  by_cases e : i.unpair.1 = 0
  · have hk := lt_of_le_of_lt (Nat.unpair_right_le i) hi
    have hn : s ≠ 0 := by omega
    simp [move, label, e, hn, hs, hk]
  · simp [move, label, e, row]

lemma B_eq (H : ℕ → ℕ) (i j : ℕ) :
    B H i j = if i.unpair.1 = j.unpair.1 then label H j.unpair.1 j.unpair.2
      else label H i.unpair.1 i.unpair.2 := by
  unfold B
  split <;> simp_all

lemma same_diagram (H G : ℕ → ℕ) {s : ℕ} (hs : s.unpair.1 = 0)
    (l : List ℕ) (hl : ∀ i ∈ l, i < s) :
    diagram (B G) (l.map (move H s)) = diagram (B H) l := by
  simp only [diagram, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i hi
  apply List.map_congr_left
  intro j hj
  simp only [same_id H (hl i hi) (hl j hj), B_eq, same_block H (hl i hi) (hl j hj),
    same_label H G hs (hl i hi), same_label H G hs (hl j hj)]

open Filter

lemma transfer {H : ℕ → ℕ} {c : Nat.Partrec.Code} {key l : List ℕ}
    (h : Holds c (B H) key l) (G : ℕ → ℕ) :
    ∀ᶠ n : ℕ in atTop, Holds c (B G) key (l.map (move H (pair 0 n))) := by
  obtain ⟨w, hw⟩ := h
  filter_upwards [eventually_gt_atTop ((l ++ w).toFinset.sup id)] with n hn
  refine ⟨w.map (move H (pair 0 n)), ?_⟩
  have hlt : ∀ i ∈ l ++ w, i < pair 0 n := by
    intro i hi
    have hle : i ≤ (l ++ w).toFinset.sup id := Finset.le_sup (f := id) (by simpa using hi)
    exact lt_of_lt_of_le (lt_of_le_of_lt hle hn) (Nat.right_le_pair 0 n)
  rw [← List.map_append, same_diagram H G (by simp) _ hlt]
  exact hw

def Represents (H : ℕ → ℕ) (c : Nat.Partrec.Code) (l : List ℕ) : Prop :=
  dom c (B H) l ∧
  (∀ x, graph c (B H) l x (H x) false) ∧
  ∀ m, dom c (B H) m → ∀ x y z,
    graph c (B H) m x y false → graph c (B H) m x z false → y = z

lemma represents_of_interp {H : ℕ → ℕ} (h : EffectivelyInterpretable (A H) (B H)) :
    ∃ c l, Represents H c l := by
  obtain ⟨c, f, _, hs, _, hg⟩ := h
  obtain ⟨l, hl, he⟩ := hs (pair 0 0)
  refine ⟨c, l, hl, fun x => (hg l hl x (H x)).1.mpr ?_, ?_⟩
  · simp [he, A, row]
  · intro m hm x y z hy hz
    exact ((hg m hm x y).1.mp hy).symm.trans ((hg m hm x z).1.mp hz)

lemma unique {H G : ℕ → ℕ} {c : Nat.Partrec.Code} {l : List ℕ}
    (h : Represents H c l) (g : Represents G c l)
    (e : l.map (fun i => H i.unpair.2) = l.map (fun i => G i.unpair.2)) :
    H = G := by
  funext x
  have hd := transfer h.1 H
  have hy := transfer (h.2.1 x) H
  have hz := transfer (g.2.1 x) H
  obtain ⟨n, hn, h₁, h₂⟩ := (hd.and (hy.and hz)).exists
  have eq : l.map (move G (pair 0 n)) = l.map (move H (pair 0 n)) := by
    apply List.map_congr_left
    intro i hi
    simp only [move, List.map_inj_left.mp e.symm i hi]
  rw [eq] at h₂
  apply h.2.2 (l.map (move H (pair 0 n))) _ x
  · simpa only [graph, List.length_map] using h₁
  · simpa only [graph, List.length_map] using h₂
  · simpa only [dom, List.length_map] using hn

lemma separation : ∃ H, ¬ EffectivelyInterpretable (A H) (B H) := by
  classical
  by_contra! h
  choose c l hl using fun H => represents_of_interp (h H)
  let code := fun H : ℕ → ℕ =>
    Encodable.encode (c H, l H, (l H).map (fun i => H i.unpair.2))
  have hi : Function.Injective code := by
    intro H G e
    obtain ⟨ec, el, em⟩ := Prod.mk.inj (Encodable.encode_injective e) |>.imp_right Prod.mk.inj
    have hg := hl G
    rw [← ec, ← el] at hg
    rw [← el] at em
    exact unique (hl H) hg em
  let D := fun n => Function.invFun code n n + 1
  have he := congrFun (Function.leftInverse_invFun hi D) (code D)
  exact Nat.succ_ne_self _ he.symm

end
end OMA.Helper

open OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_308004.main := by
  obtain ⟨H, h⟩ := separation
  exact ⟨A H, B H, strong H, h⟩
