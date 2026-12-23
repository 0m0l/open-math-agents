import OMAStatements.S_arxiv_1808_05940
import Mathlib

open OMA.S_arxiv_1808_05940

namespace OMA.P_arxiv_1808_05940

lemma skip_val {n : Nat} (v : Fin n) (i : Fin (n - 1)) :
    (skipIdx v i).val = if i.val < v.val then i.val else i.val + 1 := by
  unfold skipIdx; split <;> rfl

lemma skip_ne {n : Nat} (v : Fin n) (i : Fin (n - 1)) : skipIdx v i ≠ v := by
  intro h
  have := congrArg Fin.val h
  rw [skip_val] at this
  split_ifs at this <;> omega

lemma skip_inj {n : Nat} (v : Fin n) : Function.Injective (skipIdx v) := by
  intro i j h
  have := congrArg Fin.val h
  rw [skip_val, skip_val] at this
  apply Fin.ext
  split_ifs at this <;> omega

lemma skip_eq_iff {n : Nat} (v : Fin n) (i j : Fin (n - 1)) : skipIdx v i = skipIdx v j ↔ i = j :=
  (skip_inj v).eq_iff

def unskip {n : Nat} (v w : Fin n) (h : w ≠ v) : Fin (n - 1) :=
  if hw : w.val < v.val then ⟨w.val, by have := v.isLt; omega⟩
  else ⟨w.val - 1, by
    have : w.val ≠ v.val := fun e => h (Fin.ext e)
    have := w.isLt
    omega⟩

lemma unskip_val {n : Nat} (v w : Fin n) (h : w ≠ v) :
    (unskip v w h).val = if w.val < v.val then w.val else w.val - 1 := by
  unfold unskip; split <;> rfl

lemma skip_unskip {n : Nat} (v w : Fin n) (h : w ≠ v) : skipIdx v (unskip v w h) = w := by
  apply Fin.ext
  rw [skip_val, unskip_val]
  have : w.val ≠ v.val := fun e => h (Fin.ext e)
  split_ifs <;> omega

lemma eq_unskip_iff {n : Nat} (v w : Fin n) (h : w ≠ v) (k : Fin (n - 1)) :
    k = unskip v w h ↔ skipIdx v k = w := by
  constructor
  · intro e; rw [e, skip_unskip]
  · intro e; apply skip_inj v; rw [e, skip_unskip]

lemma skip_comm {n : Nat} (b v : Fin n) (hvb : v ≠ b) (hbv : b ≠ v) (k : Fin (n - 1 - 1)) :
    skipIdx b (skipIdx (unskip b v hvb) k) = skipIdx v (skipIdx (unskip v b hbv) k) := by
  apply Fin.ext
  simp only [skip_val, unskip_val]
  have : v.val ≠ b.val := fun e => hvb (Fin.ext e)
  split_ifs <;> omega

def Emb (H G : FinGraph) : Prop :=
  ∃ f : Fin H.n → Fin G.n, Function.Injective f ∧ ∀ i j, H.adj i j = G.adj (f i) (f j)

lemma emb_del {H G : FinGraph} (f : Fin H.n → Fin G.n) (hf : Function.Injective f)
    (hadj : ∀ i j, H.adj i j = G.adj (f i) (f j)) (v : Fin G.n) (hv : ∀ i, f i ≠ v) :
    Emb H (delVertex G v) := by
  refine ⟨fun i => unskip v (f i) (hv i), ?_, ?_⟩
  · intro i j h
    have := congrArg (skipIdx v) h
    simp only [skip_unskip] at this
    exact hf this
  · intro i j
    show H.adj i j = G.adj (skipIdx v (unskip v (f i) (hv i))) (skipIdx v (unskip v (f j) (hv j)))
    rw [skip_unskip, skip_unskip]; exact hadj i j

lemma iso_of_bij {H G : FinGraph} (f : Fin H.n → Fin G.n) (hf : Function.Injective f)
    (hs : Function.Surjective f) (hadj : ∀ i j, H.adj i j = G.adj (f i) (f j)) : IsIso H G := by
  let e := Equiv.ofBijective f ⟨hf, hs⟩
  exact ⟨f, e.symm, fun i => e.symm_apply_apply i, fun j => e.apply_symm_apply j, hadj⟩

lemma minor_of_emb_aux (k : Nat) : ∀ G H : FinGraph, G.n ≤ k → Emb H G → IsMinor H G := by
  induction k with
  | zero =>
    intro G H hk hE
    obtain ⟨f, hf, hadj⟩ := hE
    have hs : Function.Surjective f := by
      intro j; exact absurd j.isLt (by omega)
    exact IsMinor.iso (iso_of_bij f hf hs hadj)
  | succ k ih =>
    intro G H hk hE
    obtain ⟨f, hf, hadj⟩ := hE
    by_cases hs : Function.Surjective f
    · exact IsMinor.iso (iso_of_bij f hf hs hadj)
    · simp only [Function.Surjective, not_forall, not_exists] at hs
      obtain ⟨v, hv⟩ := hs
      have h1 : IsMinor H (delVertex G v) :=
        ih (delVertex G v) H (by show G.n - 1 ≤ k; omega) (emb_del f hf hadj v hv)
      exact IsMinor.trans h1 (IsMinor.delVertex v)

lemma minor_of_emb {H G : FinGraph} (h : Emb H G) : IsMinor H G :=
  minor_of_emb_aux G.n G H le_rfl h

lemma planar_of_minor {H G : FinGraph} (h : IsMinor H G) (hp : IsPlanar G) : IsPlanar H :=
  ⟨fun k => hp.1 (k.trans h), fun k => hp.2 (k.trans h)⟩

lemma planar_of_emb {H G : FinGraph} (h : Emb H G) (hp : IsPlanar G) : IsPlanar H :=
  planar_of_minor (minor_of_emb h) hp

lemma minor_n_le {H G : FinGraph} (h : IsMinor H G) : H.n ≤ G.n := by
  induction h with
  | @iso H G hi =>
    obtain ⟨f, g, hgf, _, _⟩ := hi
    have : Function.Injective f := Function.LeftInverse.injective hgf
    simpa using Fintype.card_le_of_injective f this
  | @delVertex G v => show G.n - 1 ≤ G.n; omega
  | @delEdge G u v => exact le_rfl
  | @contractEdge G u v _ => show G.n - 1 ≤ G.n; omega
  | @trans A B C _ _ ih1 ih2 => exact ih1.trans ih2

lemma length_filter_eq {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = (l.map (fun j => if p j = true then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]; omega

lemma tec_eq (G : FinGraph) : twiceEdgeCount G =
    ∑ i : Fin G.n, ∑ j : Fin G.n, if G.adj i j = true then 1 else 0 := by
  unfold twiceEdgeCount countFin
  simp only [length_filter_eq, Fin.sum_univ_def]

lemma tec_iso {H G : FinGraph} (hi : IsIso H G) : twiceEdgeCount H = twiceEdgeCount G := by
  obtain ⟨f, g, hgf, hfg, hadj⟩ := hi
  let e : Fin H.n ≃ Fin G.n := ⟨f, g, hgf, hfg⟩
  rw [tec_eq, tec_eq]
  simp only [hadj]
  exact Fintype.sum_equiv e _ _ (fun i => Fintype.sum_equiv e _ _ (fun j => rfl))

lemma delEdge_ind_le (G : FinGraph) (u v i j : Fin G.n) :
    (if (delEdge G u v).adj i j = true then 1 else 0) ≤ (if G.adj i j = true then 1 else 0) := by
  show (if (if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then false else G.adj i j) = true then 1 else 0) ≤ _
  split_ifs <;> simp_all

lemma tec_delEdge (G : FinGraph) (u v : Fin G.n) : twiceEdgeCount (delEdge G u v) ≤ twiceEdgeCount G := by
  rw [tec_eq, tec_eq]
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  exact delEdge_ind_le G u v i j

lemma tec_mono {H G : FinGraph} (h : IsMinor H G) : H.n = G.n → twiceEdgeCount H ≤ twiceEdgeCount G := by
  induction h with
  | @iso H G hi => intro _; exact (tec_iso hi).le
  | @delVertex G v => intro hn; have := v.isLt; change G.n - 1 = G.n at hn; omega
  | @delEdge G u v => intro _; exact tec_delEdge G u v
  | @contractEdge G u v _ => intro hn; have := v.isLt; change G.n - 1 = G.n at hn; omega
  | @trans A B C h1 h2 ih1 ih2 =>
    intro hn
    have a := minor_n_le h1
    have b := minor_n_le h2
    exact (ih1 (by omega)).trans (ih2 (by omega))

lemma apex_iso {H G : FinGraph} (hi : IsIso H G) : IsApex G → IsApex H := by
  rintro (hp | ⟨v, hv⟩)
  · exact Or.inl (planar_of_minor (IsMinor.iso hi) hp)
  · obtain ⟨f, g, hgf, hfg, hadj⟩ := hi
    right
    refine ⟨g v, planar_of_emb ?_ hv⟩
    refine emb_del (fun i => f (skipIdx (g v) i)) ?_ ?_ v ?_
    · intro i j hij
      exact skip_inj _ ((Function.LeftInverse.injective hgf) hij)
    · intro i j; exact hadj _ _
    · intro i hfi
      apply skip_ne (g v) i
      have := congrArg g hfi
      rw [hgf] at this
      exact this

lemma apex_delVertex (G : FinGraph) (u : Fin G.n) : IsApex G → IsApex (delVertex G u) := by
  rintro (hp | ⟨v, hv⟩)
  · exact Or.inl (planar_of_minor (IsMinor.delVertex u) hp)
  · by_cases huv : u = v
    · subst huv; exact Or.inl hv
    · right
      have hvu : v ≠ u := fun e => huv e.symm
      refine ⟨unskip u v hvu, planar_of_emb ?_ hv⟩
      refine emb_del (fun i => skipIdx u (skipIdx (unskip u v hvu) i)) ?_ ?_ v ?_
      · intro i j hij; exact skip_inj _ (skip_inj _ hij)
      · intro i j; rfl
      · intro i hi
        apply skip_ne (unskip u v hvu) i
        apply skip_inj u
        rw [hi, skip_unskip]

lemma delEdge_del_adj1 (G : FinGraph) (a b v : Fin G.n) (hva : v = a ∨ v = b) (i j : Fin (G.n - 1)) :
    (delVertex (delEdge G a b) v).adj i j = (delVertex G v).adj i j := by
  show (if (skipIdx v i = a ∧ skipIdx v j = b) ∨ (skipIdx v i = b ∧ skipIdx v j = a) then false
    else G.adj (skipIdx v i) (skipIdx v j)) = G.adj (skipIdx v i) (skipIdx v j)
  rw [if_neg]
  have h1 := skip_ne v i
  have h2 := skip_ne v j
  rcases hva with h | h <;> rw [← h] <;> tauto

lemma delEdge_del_adj2 (G : FinGraph) (a b v : Fin G.n) (ha : a ≠ v) (hb : b ≠ v) (i j : Fin (G.n - 1)) :
    (delVertex (delEdge G a b) v).adj i j =
      (delEdge (delVertex G v) (unskip v a ha) (unskip v b hb)).adj i j := by
  show (if (skipIdx v i = a ∧ skipIdx v j = b) ∨ (skipIdx v i = b ∧ skipIdx v j = a) then false
    else G.adj (skipIdx v i) (skipIdx v j)) =
    (if (i = unskip v a ha ∧ j = unskip v b hb) ∨ (i = unskip v b hb ∧ j = unskip v a ha) then false
    else G.adj (skipIdx v i) (skipIdx v j))
  simp only [eq_unskip_iff]

lemma apex_delEdge (G : FinGraph) (a b : Fin G.n) : IsApex G → IsApex (delEdge G a b) := by
  rintro (hp | ⟨v, hv⟩)
  · exact Or.inl (planar_of_minor (IsMinor.delEdge a b) hp)
  · right
    refine ⟨v, ?_⟩
    by_cases hva : v = a ∨ v = b
    · refine planar_of_emb (G := delVertex G v) ⟨fun i => i, fun i j h => h, ?_⟩ hv
      intro i j
      exact delEdge_del_adj1 G a b v hva i j
    · push Not at hva
      obtain ⟨hva, hvb⟩ := hva
      have ha : a ≠ v := fun e => hva e.symm
      have hb : b ≠ v := fun e => hvb e.symm
      have hp2 : IsPlanar (delEdge (delVertex G v) (unskip v a ha) (unskip v b hb)) :=
        planar_of_minor (IsMinor.delEdge _ _) hv
      refine planar_of_emb (G := delEdge (delVertex G v) (unskip v a ha) (unskip v b hb))
        ⟨fun i => i, fun i j h => h, ?_⟩ hp2
      intro i j
      exact delEdge_del_adj2 G a b v ha hb i j

lemma contract_adj_off (G : FinGraph) (a b : Fin G.n) (p q : Fin (G.n - 1))
    (hp : skipIdx b p ≠ a) (hq : skipIdx b q ≠ a) :
    (contractEdge G a b).adj p q = G.adj (skipIdx b p) (skipIdx b q) := by
  show (if p = q then false else if skipIdx b p = a then G.adj a (skipIdx b q) || G.adj b (skipIdx b q)
      else if skipIdx b q = a then G.adj (skipIdx b p) a || G.adj (skipIdx b p) b
      else G.adj (skipIdx b p) (skipIdx b q)) = _
  by_cases hpq : p = q
  · subst hpq; simp [G.irrefl]
  · simp [hpq, hp, hq]

lemma contract_comm_adj (G : FinGraph) (a b v : Fin G.n) (ha : a ≠ v) (hb : b ≠ v) (hvb : v ≠ b)
    (i j : Fin (G.n - 1 - 1)) :
    (delVertex (contractEdge G a b) (unskip b v hvb)).adj i j =
      (contractEdge (delVertex G v) (unskip v a ha) (unskip v b hb)).adj i j := by
  show (if skipIdx (unskip b v hvb) i = skipIdx (unskip b v hvb) j then false
      else if skipIdx b (skipIdx (unskip b v hvb) i) = a then
        G.adj a (skipIdx b (skipIdx (unskip b v hvb) j)) || G.adj b (skipIdx b (skipIdx (unskip b v hvb) j))
      else if skipIdx b (skipIdx (unskip b v hvb) j) = a then
        G.adj (skipIdx b (skipIdx (unskip b v hvb) i)) a || G.adj (skipIdx b (skipIdx (unskip b v hvb) i)) b
      else G.adj (skipIdx b (skipIdx (unskip b v hvb) i)) (skipIdx b (skipIdx (unskip b v hvb) j))) =
    (if i = j then false
      else if skipIdx (unskip v b hb) i = unskip v a ha then
        G.adj (skipIdx v (unskip v a ha)) (skipIdx v (skipIdx (unskip v b hb) j)) ||
          G.adj (skipIdx v (unskip v b hb)) (skipIdx v (skipIdx (unskip v b hb) j))
      else if skipIdx (unskip v b hb) j = unskip v a ha then
        G.adj (skipIdx v (skipIdx (unskip v b hb) i)) (skipIdx v (unskip v a ha)) ||
          G.adj (skipIdx v (skipIdx (unskip v b hb) i)) (skipIdx v (unskip v b hb))
      else G.adj (skipIdx v (skipIdx (unskip v b hb) i)) (skipIdx v (skipIdx (unskip v b hb) j)))
  simp only [skip_comm b v hvb hb, skip_unskip, skip_eq_iff, eq_unskip_iff]

lemma apex_contract (G : FinGraph) (a b : Fin G.n) (hab : G.adj a b = true) :
    IsApex G → IsApex (contractEdge G a b) := by
  rintro (hp | ⟨v, hv⟩)
  · exact Or.inl (planar_of_minor (IsMinor.contractEdge a b hab) hp)
  · right
    have hab' : a ≠ b := by
      intro e; rw [e, G.irrefl] at hab; exact Bool.false_ne_true hab
    by_cases hv' : v = a ∨ v = b
    · have hne : ∀ i, skipIdx b (skipIdx (unskip b a hab') i) ≠ a := fun i h =>
        skip_ne (unskip b a hab') i (skip_inj b (h.trans (skip_unskip b a hab').symm))
      refine ⟨unskip b a hab', planar_of_emb ?_ hv⟩
      refine emb_del (fun i => skipIdx b (skipIdx (unskip b a hab') i)) ?_ ?_ v ?_
      · intro i j h; exact skip_inj _ (skip_inj _ h)
      · intro i j
        show (contractEdge G a b).adj (skipIdx (unskip b a hab') i) (skipIdx (unskip b a hab') j) = _
        exact contract_adj_off G a b _ _ (hne i) (hne j)
      · intro i h
        rcases hv' with h' | h'
        · exact hne i (h.trans h')
        · exact skip_ne _ _ (h.trans h')
    · push Not at hv'
      obtain ⟨hva, hvb⟩ := hv'
      have ha : a ≠ v := fun e => hva e.symm
      have hb : b ≠ v := fun e => hvb e.symm
      refine ⟨unskip b v hvb, ?_⟩
      have hadj' : (delVertex G v).adj (unskip v a ha) (unskip v b hb) = true := by
        show G.adj (skipIdx v (unskip v a ha)) (skipIdx v (unskip v b hb)) = true
        rw [skip_unskip, skip_unskip]; exact hab
      have hp2 := planar_of_minor (IsMinor.contractEdge _ _ hadj') hv
      refine planar_of_emb (G := contractEdge (delVertex G v) (unskip v a ha) (unskip v b hb))
        ⟨fun i => i, fun i j h => h, ?_⟩ hp2
      intro i j
      exact contract_comm_adj G a b v ha hb hvb i j

lemma apex_minor {H G : FinGraph} (h : IsMinor H G) : IsApex G → IsApex H := by
  induction h with
  | @iso H G hi => exact apex_iso hi
  | @delVertex G u => exact apex_delVertex G u
  | @delEdge G a b => exact apex_delEdge G a b
  | @contractEdge G a b hab => exact apex_contract G a b hab
  | @trans A B C _ _ ih1 ih2 => exact fun h => ih1 (ih2 h)

lemma minor_refl (G : FinGraph) : IsMinor G G :=
  IsMinor.iso ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

lemma planar_small (G : FinGraph) (h : G.n ≤ 4) : IsPlanar G :=
  ⟨fun hm => by have := minor_n_le hm; change 5 ≤ G.n at this; omega,
   fun hm => by have := minor_n_le hm; change 6 ≤ G.n at this; omega⟩

lemma tec_K5 : twiceEdgeCount (completeGraph 5) = 20 := by decide

lemma planar_K5_minus (G : FinGraph) (hn : G.n = 5) (he : twiceEdgeCount G < 20) : IsPlanar G :=
  ⟨fun hm => by
    have := tec_mono hm (by rw [hn]; rfl)
    have h20 := tec_K5
    omega,
   fun hm => by have := minor_n_le hm; change 6 ≤ G.n at this; omega⟩

def pick (u v : Fin 6) : Fin 6 := if u ≠ 0 ∧ v ≠ 0 then 0 else if u ≠ 1 ∧ v ≠ 1 then 1 else 2

lemma k6e_count : ∀ u v : Fin 6, u ≠ v →
    twiceEdgeCount (delVertex (delEdge (completeGraph 6) u v) (pick u v)) < 20 := by
  decide +kernel

lemma K5_emb (v : Fin 6) : Emb (completeGraph 5) (delVertex (completeGraph 6) v) :=
  ⟨fun i => i, fun i j h => h, fun i j => by
    show decide (i ≠ j) = decide (skipIdx v i ≠ skipIdx v j)
    by_cases h : i = j
    · subst h; simp
    · have h' : skipIdx v i ≠ skipIdx v j := fun e => h (skip_inj v e)
      simp [h, h']⟩

lemma K6_mm : IsMinorMinimalNonApex (completeGraph 6) := by
  have hK5 : ¬ IsPlanar (completeGraph 5) := fun hp => hp.1 (minor_refl _)
  have hK5' : ∀ v : Fin 6, ¬ IsPlanar (delVertex (completeGraph 6) v) := fun v hp =>
    hK5 (planar_of_emb (K5_emb v) hp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (hp | ⟨v, hv⟩)
    · exact hK5' (0 : Fin 6) (planar_of_minor (IsMinor.delVertex (G := completeGraph 6) (0 : Fin 6)) hp)
    · exact hK5' v hv
  · intro v
    right
    exact ⟨⟨0, by show 0 < 6 - 1; decide⟩, planar_small _ (by show 6 - 1 - 1 ≤ 4; decide)⟩
  · intro u v huv
    right
    have hne : u ≠ v := by
      intro e; subst e; rw [(completeGraph 6).irrefl] at huv; exact Bool.false_ne_true huv
    exact ⟨pick u v, planar_K5_minus _ rfl (k6e_count u v hne)⟩
  · intro u v _
    right
    exact ⟨⟨0, by show 0 < 6 - 1; decide⟩, planar_small _ (by show 6 - 1 - 1 ≤ 4; decide)⟩

lemma nonapex_of_two {A B G : FinGraph} (hA : ¬ IsPlanar A) (hB : ¬ IsPlanar B)
    (fA : Fin A.n → Fin G.n) (hfA : Function.Injective fA)
    (hadjA : ∀ i j, A.adj i j = G.adj (fA i) (fA j))
    (fB : Fin B.n → Fin G.n) (hfB : Function.Injective fB)
    (hadjB : ∀ i j, B.adj i j = G.adj (fB i) (fB j))
    (hdisj : ∀ i j, fA i ≠ fB j) : ¬ IsApex G := by
  rintro (hp | ⟨v, hv⟩)
  · exact hA (planar_of_emb ⟨fA, hfA, hadjA⟩ hp)
  · by_cases h : ∃ i, fA i = v
    · obtain ⟨i, hi⟩ := h
      exact hB (planar_of_emb (emb_del fB hfB hadjB v (fun j hj => hdisj i j (hi.trans hj.symm))) hv)
    · push Not at h
      exact hA (planar_of_emb (emb_del fA hfA hadjA v h) hv)

lemma part6 (G₁ G₂ : FinGraph) (h1 : ¬ IsPlanar G₁) (h2 : ¬ IsPlanar G₂) :
    ¬ IsApex (disjointUnion G₁ G₂) := by
  refine nonapex_of_two h1 h2
    (fun i => ⟨i.val, by have := i.isLt; show i.val < G₁.n + G₂.n; omega⟩) ?_ ?_
    (fun j => ⟨G₁.n + j.val, by have := j.isLt; show G₁.n + j.val < G₁.n + G₂.n; omega⟩) ?_ ?_ ?_
  · intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    exact this
  · intro i j
    simp [disjointUnion, i.isLt, j.isLt]
  · intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    simp at this
    exact this
  · intro i j
    simp [disjointUnion]
  · intro i j h
    have := congrArg Fin.val h
    simp at this
    have := i.isLt
    omega

lemma ind_inj (G : FinGraph) (S : Fin G.n → Bool) :
    Function.Injective (fun i : Fin (inducedSubgraph G S).n => ((List.finRange G.n).filter S)[i]) := by
  intro i j h
  have hnd : ((List.finRange G.n).filter S).Nodup := (List.nodup_finRange G.n).filter S
  simp only [Fin.getElem_fin] at h
  exact Fin.ext (hnd.getElem_inj_iff.mp h)

lemma ind_mem (G : FinGraph) (S : Fin G.n → Bool) (i : Fin (inducedSubgraph G S).n) :
    S (((List.finRange G.n).filter S)[i]) = true :=
  (List.mem_filter.mp (List.getElem_mem _)).2

lemma side_disj {n : Nat} (x y : Fin n) (sA : Fin n → Bool) (hxy : x ≠ y) (v : Fin n) :
    side1MinusX x y sA v = true → side2MinusY x y sA v = true → False := by
  simp only [side1MinusX, side2MinusY, decide_eq_true_eq]
  rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩) <;> simp_all

lemma part7 (G : FinGraph) (x y : Fin G.n) (sA : Fin G.n → Bool) (hxy : x ≠ y)
    (h1 : ¬ IsPlanar (inducedSubgraph G (side1MinusX x y sA)))
    (h2 : ¬ IsPlanar (inducedSubgraph G (side2MinusY x y sA))) : ¬ IsApex G :=
  nonapex_of_two h1 h2 _ (ind_inj G _) (fun _ _ => rfl) _ (ind_inj G _) (fun _ _ => rfl)
    (fun i j h => side_disj x y sA hxy _ (ind_mem G _ i) (h ▸ ind_mem G _ j))

lemma part8 (G : FinGraph) (x y u : Fin G.n) (sA : Fin G.n → Bool) (hmm : IsMinorMinimalNonApex G)
    (hxy : x ≠ y) (hux : u ≠ x) (hsu : sA u = true) (hxu : G.adj x u = true)
    (h1 : ¬ IsPlanar (inducedSubgraph G (side1MinusX x y sA)))
    (h2 : ¬ IsPlanar (inducedSubgraph G (side2MinusY x y sA))) : False := by
  have hap := hmm.2.2.1 x u hxu
  have hx1 : side1MinusX x y sA x = false := by simp [side1MinusX, hxy]
  have hu2 : side2MinusY x y sA u = false := by simp [side2MinusY, hux, hsu]
  have k1 : ∀ p, side1MinusX x y sA p = true → p ≠ x := fun p hp e => by
    rw [e, hx1] at hp; exact Bool.false_ne_true hp
  have k2 : ∀ p, side2MinusY x y sA p = true → p ≠ u := fun p hp e => by
    rw [e, hu2] at hp; exact Bool.false_ne_true hp
  refine nonapex_of_two h1 h2 (G := delEdge G x u) _ (ind_inj G _) ?_ _ (ind_inj G _) ?_
    (fun i j h => side_disj x y sA hxy _ (ind_mem G _ i) (h ▸ ind_mem G _ j)) hap
  · intro i j
    have mi := k1 _ (ind_mem G _ i)
    have mj := k1 _ (ind_mem G _ j)
    show _ = (if _ then false else _)
    rw [if_neg]
    · rfl
    · rintro (⟨e, _⟩ | ⟨_, e⟩)
      · exact mi e
      · exact mj e
  · intro i j
    have mi := k2 _ (ind_mem G _ i)
    have mj := k2 _ (ind_mem G _ j)
    show _ = (if _ then false else _)
    rw [if_neg]
    · rfl
    · rintro (⟨_, e⟩ | ⟨e, _⟩)
      · exact mj e
      · exact mi e

end OMA.P_arxiv_1808_05940

open OMA.P_arxiv_1808_05940 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05940.main := by
  refine ⟨fun H G h hp => planar_of_minor h hp, fun H G h ha => apex_minor h ha,
    fun H G h => minor_n_le h, fun H G h hn => tec_mono h hn, K6_mm,
    fun G₁ G₂ h1 h2 => part6 G₁ G₂ h1 h2, ?_, ?_⟩
  · intro G x y sA hsep h1 h2
    exact part7 G x y sA hsep.1 h1 h2
  · intro G x y u sA hmm hsep hux _ hsu hxu ⟨h1, h2⟩
    exact part8 G x y u sA hmm hsep.1 hux hsu hxu h1 h2
