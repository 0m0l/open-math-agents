import OMAStatements.S_mo_220031
import Mathlib

-- Problem: mo-220031
-- Upstream: https://mathoverflow.net/questions/220031
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_220031
open OMA.S_mo_220031

variable {r p n : ℕ} {a : Fin (r+1) → ℤ} {M : AbGroup}

local instance z (G : AbGroup) : Zero G.Carrier := ⟨G.zero⟩
local instance ad (G : AbGroup) : Add G.Carrier := ⟨G.add⟩
local instance ng (G : AbGroup) : Neg G.Carrier := ⟨G.neg⟩
local instance group (G : AbGroup) : AddCommGroup G.Carrier where
  add := G.add
  zero := G.zero
  neg := G.neg
  add_assoc := G.add_assoc
  add_comm := G.add_comm
  zero_add := G.zero_add
  add_zero := G.add_zero
  neg_add_cancel := G.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem mem (t : Simplex r p) (j : Fin (r+1)) (l : ℕ) :
    memSimplexAux t j l = true ↔ ∃ i, i.val < l ∧ t.toFun i = j := by
  induction l with
  | zero => simp [memSimplexAux]
  | succ l ih =>
    rw [memSimplexAux]
    split
    · rename_i h
      by_cases e : t.toFun ⟨l,h⟩ = j
      · simp [e]
        exact ⟨⟨l,h⟩, le_rfl, e⟩
      · simp only [beq_iff_eq, e, ↓reduceIte, ih]
        refine ⟨fun ⟨i,u,v⟩ => ⟨i, by omega, v⟩, fun ⟨i,u,v⟩ => ⟨i, ?_, v⟩⟩
        have : i.val ≠ l := fun w => e ((congrArg t.toFun (Fin.ext w.symm)).trans v)
        omega
    · rw [ih]
      exact ⟨fun ⟨i,_,v⟩ => ⟨i, by omega, v⟩, fun ⟨i,_,v⟩ => ⟨i, by omega, v⟩⟩

theorem support (a : Fin (r+1) → ℤ) (t : Simplex r p) :
    supportedOnBool a t = true ↔ SupportedOn a t := by
  have aux (l : ℕ) : supportedOnAux a t l = true ↔
      ∀ j : Fin (r+1), j.val < l → a j < 0 → ∃ i, t.toFun i = j := by
    induction l with
    | zero => simp [supportedOnAux]
    | succ l ih =>
      rw [supportedOnAux]
      split
      · rename_i h
        rw [Bool.and_eq_true, ih]
        have m : memSimplex t ⟨l,h⟩ = true ↔ ∃ i, t.toFun i = ⟨l,h⟩ := by
          simp only [memSimplex, mem, Fin.isLt, true_and]
        constructor
        · rintro ⟨u,v⟩ j hj hj'
          by_cases e : j.val = l
          · obtain rfl : j = ⟨l,h⟩ := Fin.ext e
            exact m.mp (by simpa [hj'] using u)
          exact v j (by omega) hj'
        · intro u
          refine ⟨?_, fun j hj => u j (by omega)⟩
          split
          · exact m.mpr (u _ (Nat.lt_succ_self l) ‹_›)
          · rfl
      · rw [ih]
        exact ⟨fun u j _ => u j (by omega), fun u j _ => u j (by omega)⟩
  simpa only [supportedOnBool, SupportedOn, Fin.isLt, forall_const] using aux (r+1)

theorem sums (f : Fin n → M.Carrier) : abSum M f = ∑ i, f i := by
  induction n with
  | zero => simp [abSum]; rfl
  | succ n ih => rw [abSum, ih, Fin.sum_univ_castSucc]; rfl

def s (k : ℕ) (x : M.Carrier) : M.Carrier := if k % 2 = 0 then x else -x

theorem ss (i : ℕ) (x : M.Carrier) : s i (s i x) = x := by simp [s]; split <;> simp
theorem sz (i : ℕ) : s i (0 : M.Carrier) = 0 := by simp [s]
theorem ssum (i : ℕ) (f : Fin n → M.Carrier) :
    s i (∑ j, f j) = ∑ j, s i (f j) := by
  unfold s
  split <;> simp_all only [Finset.sum_neg_distrib]

def valC (c : CechCochain r a p M) (t : Simplex r p) : M.Carrier :=
  if h : supportedOnBool a t = true then c t h else 0

theorem diff (c : CechCochain r a p M) (t : Simplex r (p+1)) :
    valC (cechDiff c) t = ∑ i, s i.val (valC c (face t i)) := by
  unfold valC
  split
  · rw [cechDiff, sums]
    apply Finset.sum_congr rfl
    intro i _
    split
    · rfl
    · exact (sz _).symm
  · rename_i h
    symm
    apply Finset.sum_eq_zero
    intro i _
    split
    · rename_i u
      exact False.elim (h ((support a t).mpr fun j hj => by
        obtain ⟨k,hk⟩ := (support a _).mp u j hj
        exact ⟨skipIdx i k,hk⟩))
    · exact sz _

theorem sk (i : Fin (n+1)) (j : Fin n) : skipIdx i j = i.succAbove j := by
  rfl

theorem sv (i : Fin (n+1)) (j : Fin n) :
    (skipIdx i j).val = if j.val < i.val then j.val else j.val+1 := by
  unfold skipIdx
  split <;> rfl

def other (i : Fin (n+1)) (j : Fin n) : Fin n :=
  ⟨if j.val < i.val then i.val-1 else i.val, by split <;> omega⟩

theorem back (i : Fin (n+1)) (j : Fin n) :
    skipIdx (skipIdx i j) (other i j) = i ∧ other (skipIdx i j) (other i j) = j := by
  constructor <;> apply Fin.ext <;> simp only [sv, other] <;> split_ifs <;> omega

theorem signs (i : Fin (n+1)) (j : Fin n) (x : M.Carrier) :
    s i.val (s j.val x) = -s (skipIdx i j).val (s (other i j).val x) := by
  have pair (u v : ℕ) : s u (s v x) = if (u+v)%2 = 0 then x else -x := by
    unfold s
    split_ifs <;> first | rfl | exact neg_neg _ | omega
  rw [pair, pair, sv]
  simp only [other]
  split_ifs <;> first | rfl | exact (neg_neg _).symm | omega

theorem extS {t u : Simplex r p} (h : t.toFun = u.toFun) : t = u := by
  cases t; cases u; congr

theorem ff (t : Simplex r (p+2)) (i : Fin (p+3)) (j : Fin (p+2)) :
    face (face t i) j = face (face t (skipIdx i j)) (other i j) := by
  apply extS
  funext k
  apply congrArg t.toFun
  apply Fin.ext
  simp only [sv, other]
  split_ifs <;> omega

theorem square (c : CechCochain r a p M) :
    cechDiff (cechDiff c) = cechZero r a (p+2) M := by
  funext t h
  have e : valC (cechDiff (cechDiff c)) t = 0 := by
    simp only [diff, ssum]
    let f := fun q : Fin (p+3) × Fin (p+2) =>
      s q.1.val (s q.2.val (valC c (face (face t q.1) q.2)))
    change (∑ i, ∑ j, f (i,j)) = 0
    rw [← Fintype.sum_prod_type]
    apply Finset.sum_involution (fun q _ => (skipIdx q.1 q.2, other q.1 q.2))
    · rintro ⟨i,j⟩ _
      dsimp [f]
      rw [signs i j, ff t i j, neg_add_cancel]
    · rintro ⟨i,j⟩ _ _ e
      exact i.succAbove_ne j (congrArg Prod.fst e)
    · intros; exact Finset.mem_univ _
    · rintro ⟨i,j⟩ _
      exact Prod.ext (back i j).1 (back i j).2
  simp only [valC, h, ↓reduceDIte] at e
  exact e

theorem mono (t : Simplex r p) : StrictMono t.toFun := fun _ _ => t.strictMono _ _

theorem rangeF (t : Simplex r (p+1)) (i : Fin (p+2)) :
    Set.range t.toFun = insert (t.toFun i) (Set.range (face t i).toFun) := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    by_cases h : j = i
    · exact Or.inl (congrArg _ h)
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    exact Or.inr ⟨k,rfl⟩
  · rintro (e | ⟨k,rfl⟩)
    · exact ⟨i,e.symm⟩
    exact ⟨skipIdx i k,rfl⟩

theorem absent (t : Simplex r (p+1)) (i : Fin (p+2)) :
    t.toFun i ∉ Set.range (face t i).toFun := by
  rintro ⟨k,h⟩
  exact i.succAbove_ne k ((mono t).injective h)

theorem insertV (t : Simplex r p) (v : Fin (r+1)) (h : v ∉ Set.range t.toFun) :
    ∃ (u : Simplex r (p+1)) (i : Fin (p+2)), u.toFun i = v ∧ face u i = t := by
  let b := Finset.univ.image t.toFun
  have hb : (↑b : Set (Fin (r+1))) = Set.range t.toFun := by ext; simp [b]
  have hv : v ∉ b := by change v ∉ (↑b : Set _); rwa [hb]
  have hc : (insert v b).card = p+2 := by
    rw [Finset.card_insert_of_notMem hv, show b.card = p+1 by
      simp [b, Finset.card_image_of_injective _ (mono t).injective]]
  let e := (insert v b).orderEmbOfFin hc
  let u : Simplex r (p+1) := ⟨e, fun _ _ hlt => e.strictMono hlt⟩
  have hu : Set.range u.toFun = insert v (Set.range t.toFun) := by
    rw [← hb, ← Finset.coe_insert]
    exact Finset.range_orderEmbOfFin _ hc
  obtain ⟨i,hi⟩ : v ∈ Set.range u.toFun := hu.symm ▸ Set.mem_insert _ _
  refine ⟨u,i,hi,extS (((mono _).range_inj (mono t)).mp ?_)⟩
  rw [rangeF u i, hi] at hu
  have hn := absent u i
  rw [hi] at hn
  ext x
  have hx := Set.ext_iff.mp hu x
  simp only [Set.mem_insert_iff] at hx
  by_cases he : x = v
  · subst x; simp [hn,h]
  simpa [he] using hx

noncomputable def cone (v : Fin (r+1)) (c : CechCochain r a (p+1) M)
    (t : Simplex r p) : M.Carrier := by
  classical
  exact if h : ∃ q : Simplex r (p+1) × Fin (p+2), q.1.toFun q.2 = v ∧ face q.1 q.2 = t
    then s h.choose.2.val (valC c h.choose.1) else 0

theorem coneF (c : CechCochain r a (p+1) M) (u : Simplex r (p+1)) (i : Fin (p+2)) :
    cone (u.toFun i) c (face u i) = s i.val (valC c u) := by
  unfold cone
  split
  · rename_i h
    obtain ⟨he,hf⟩ := h.choose_spec
    have eq : h.choose.1 = u := by
      apply extS
      apply ((mono _).range_inj (mono _)).mp
      rw [rangeF _ h.choose.2, he, hf, ← rangeF]
    rw [eq] at he ⊢
    rw [(mono u).injective he]
  · rename_i h
    exact (h ⟨(u,i),rfl,rfl⟩).elim

theorem coneZ (v : Fin (r+1)) (c : CechCochain r a (p+1) M)
    (t : Simplex r p) (h : v ∈ Set.range t.toFun) : cone v c t = 0 := by
  unfold cone
  split
  · rename_i e
    obtain ⟨he,hf⟩ := e.choose_spec
    have hn := absent e.choose.1 e.choose.2
    rw [he,hf] at hn
    contradiction
  · rfl

theorem coneVal (v : Fin (r+1)) (hv : 0 ≤ a v) (c : CechCochain r a (p+1) M)
    (t : Simplex r p) : valC (a := a) (M := M) (fun u _ => cone v c u) t = cone v c t := by
  unfold valC
  split
  · rfl
  · rename_i h
    by_cases e : v ∈ Set.range t.toFun
    · exact (coneZ v c t e).symm
    obtain ⟨u,i,rfl,rfl⟩ := insertV t v e
    rw [coneF]
    have hn : ¬ supportedOnBool a u = true := by
      intro hu
      apply h
      apply (support _ _).mpr
      intro j hj
      have hh : j ∈ Set.range u.toFun := (support _ _).mp hu j hj
      rw [rangeF u i, Set.mem_insert_iff] at hh
      exact hh.resolve_left (fun eq => (not_lt.mpr hv) (eq ▸ hj))
    rw [valC, dif_neg hn, sz]

theorem signsC (i : Fin (n+1)) (j : Fin n) (x : M.Carrier) :
    s j.val (s (other i j).val x) = -s i.val (s (skipIdx i j).val x) := by
  have pair (u v : ℕ) : s u (s v x) = if (u+v)%2 = 0 then x else -x := by
    unfold s
    split_ifs <;> first | rfl | exact neg_neg _ | omega
  rw [pair, pair, sv]
  simp only [other]
  split_ifs <;> first | rfl | exact (neg_neg _).symm | omega

theorem closed (c : CechCochain r a p M) (hc : cechDiff c = cechZero r a (p+1) M)
    (u : Simplex r (p+1)) : (∑ i, s i.val (valC c (face u i))) = 0 := by
  rw [← diff, hc, valC]
  split <;> rfl

theorem contract (v : Fin (r+1)) (c : CechCochain r a (p+1) M)
    (hc : cechDiff c = cechZero r a (p+2) M) (t : Simplex r (p+1)) :
    (∑ j, s j.val (cone v c (face t j))) = valC c t := by
  by_cases e : v ∈ Set.range t.toFun
  · obtain ⟨i,rfl⟩ := e
    rw [Fin.sum_univ_succAbove _ i, coneF, ss]
    have hz (j : Fin (p+1)) : cone (t.toFun i) c (face t (i.succAbove j)) = 0 := by
      apply coneZ
      exact ⟨other i j, congrArg t.toFun (back i j).1⟩
    simp only [hz, sz, Finset.sum_const_zero, add_zero]
  obtain ⟨u,i,rfl,rfl⟩ := insertV t v e
  have h := closed c hc u
  rw [Fin.sum_univ_succAbove _ i] at h
  have he := congrArg (s (M := M) i.val) (eq_neg_of_add_eq_zero_left h)
  have sn (x : M.Carrier) : s i.val (-x) = -s i.val x := by unfold s; split <;> rfl
  rw [ss, sn, ssum, ← Finset.sum_neg_distrib] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  rw [ff u i j]
  have hi : (face u (skipIdx i j)).toFun (other i j) = u.toFun i :=
    congrArg u.toFun (back i j).1
  have hf := coneF c (face u (skipIdx i j)) (other i j)
  rw [hi] at hf
  rw [hf, signsC]
  rfl

theorem fs (f : Fin n → ℤ) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]

theorem higher (ha : finSum a = 0) (c : CechCochain r a (p+1) M)
    (hc : cechDiff c = cechZero r a (p+2) M) :
    ∃ b : CechCochain r a p M, cechDiff b = c := by
  obtain ⟨v,hv⟩ : ∃ v, 0 ≤ a v := by
    by_contra! h
    rw [fs] at ha
    exact (Finset.sum_neg (s := Finset.univ) (fun i _ => h i) Finset.univ_nonempty).ne ha
  let b : CechCochain r a p M := fun t _ => cone v c t
  refine ⟨b, ?_⟩
  funext t ht
  have e := diff b t
  simp only [b, coneVal v hv, contract v c hc] at e
  simp only [valC, ht, ↓reduceDIte] at e
  exact e

def pt (v : Fin (r+1)) : Simplex r 0 := ⟨fun _ => v, fun i j h => by omega⟩

theorem point (t : Simplex r 0) : t = pt (t.toFun 0) := by
  apply extS
  funext i
  rw [show i = 0 by omega]
  rfl

theorem constant (c : CechCochain r a 0 M) (hc : cechDiff c = cechZero r a 1 M)
    (t u : Simplex r 0) : valC c t = valC c u := by
  have step (x y : Fin (r+1)) (h : x < y) : valC c (pt x) = valC c (pt y) := by
    let w : Simplex r 1 := ⟨![x,y], by
      intro i j hij
      rw [show i = 0 by apply Fin.ext; change i.val = 0; omega, show j = 1 by apply Fin.ext; change j.val = 1; omega]
      exact h⟩
    have e := closed c hc w
    rw [Fin.sum_univ_two] at e
    have e0 : face w 0 = pt y := by rw [point (face w 0)]; rfl
    have e1 : face w 1 = pt x := by rw [point (face w 1)]; rfl
    rw [e0,e1] at e
    exact (eq_of_sub_eq_zero (show valC c (pt y) - valC c (pt x) = 0 by
      rw [sub_eq_add_neg]; exact e)).symm
  rw [point t, point u]
  rcases lt_trichotomy (t.toFun 0) (u.toFun 0) with h|h|h
  · exact step _ _ h
  · rw [h]
  · exact (step _ _ h).symm

theorem full (t : Simplex r p) : supportedOnBool (fun _ => 0) t = true :=
  (support _ _).mpr fun _ h => (lt_irrefl _ h).elim

theorem augClosed (r : ℕ) (m : M.Carrier) :
    cechDiff (cechAug r M m) = cechZero r (fun _ => 0) 1 M := by
  funext t h
  have e := diff (cechAug r M m) t
  rw [Fin.sum_univ_two] at e
  simp only [valC, full, ↓reduceDIte, cechAug] at e
  exact e.trans (add_neg_cancel m)

theorem trivialKer (ha : finSum a = 0) (hn : ∃ j, a j ≠ 0) (c : CechCochain r a 0 M)
    (hc : cechDiff c = cechZero r a 1 M) : c = cechZero r a 0 M := by
  rw [fs] at ha
  obtain ⟨j,hj⟩ : ∃ j, a j < 0 := by
    by_contra! h
    obtain ⟨j,hj⟩ := hn
    exact (Finset.sum_pos' (fun i _ => h i)
      ⟨j,Finset.mem_univ _,lt_of_le_of_ne (h j) (Ne.symm hj)⟩).ne' ha
  obtain ⟨v,hv⟩ : ∃ v, 0 ≤ a v := by
    by_contra! h
    exact (Finset.sum_neg (s := Finset.univ) (fun i _ => h i) Finset.univ_nonempty).ne ha
  have hu : ¬ supportedOnBool a (pt v) = true := by
    intro h
    obtain ⟨k,hk⟩ := (support _ _).mp h j hj
    change v = j at hk
    subst v
    omega
  funext t ht
  have e := constant c hc t (pt v)
  rw [valC, dif_pos ht, valC, dif_neg hu] at e
  exact e

end OMA.Aux_mo_220031

open OMA.S_mo_220031 OMA.Aux_mo_220031

theorem OMA.solution : type_of% @OMA.S_mo_220031.main := by
  refine ⟨fun a t => support a t, fun _ _ _ _ c => square c,
    fun _ _ ha _ _ c hc => higher ha c hc, ?_,
    fun _ _ ha hn _ c hc => trivialKer ha hn c hc,
    ⟨rfl, by change true ≠ false; decide, fun _ _ ha _ c hc => higher ha c hc⟩,
    ?_, ?_, ?_, ?_, by decide⟩
  · intro r M
    refine ⟨fun m => augClosed r m, ?_⟩
    intro c hc
    let u : Simplex r 0 := pt 0
    refine ⟨c u (full u), ?_, ?_⟩
    · funext t ht
      have e := constant c hc u t
      rw [valC, dif_pos (full u), valC, dif_pos ht] at e
      exact e
    · intro m hm
      exact congrFun (congrFun hm u) (full u)
  · intro p
    simp only [sectionAction, mul_one]
    constructor
    · intro h
      refine ⟨⟨fun k => p.coeff (k+1), p.deg, fun k hk => p.vanish _ (by omega)⟩, ?_⟩
      intro k
      cases k with
      | zero => exact h
      | succ k => rfl
    · rintro ⟨q,h⟩
      exact h 0
  · exact fun _ _ hn h => (mul_eq_zero.mp h).resolve_left hn
  · exact fun _ h k => h (k+1)
  · change (0 : ℤ) * 1 = 0
    rfl
