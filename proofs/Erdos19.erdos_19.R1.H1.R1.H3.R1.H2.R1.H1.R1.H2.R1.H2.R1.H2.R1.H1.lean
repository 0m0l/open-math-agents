import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1`:
Self-contained clean-room Kierstead-Kostochka (2008) formalization of the Hajnal-Szemeredi
theorem for `Delta <= 4` (`E19KK2008.hajnal_szemeredi_le4`), proving every finite simple graph
of maximum degree `<= r <= 4` admits an equitable `(r + 1)`-coloring.
Applied to the intersection graph of `L3` with `q = Delta + 1`, combined with the linearity
identity `sum_{v in b} dv(v) = 3 + dg(b)` for every triple `b in L3`, this contradicts `not Opt-MCVC`. -/

open Finset
open scoped Classical

namespace E19KK2008

variable {V : Type*} [Fintype V] [DecidableEq V]

def Proper (adj : V → V → Prop) {k : ℕ} (f : V → Fin k) : Prop :=
  ∀ u v : V, adj u v → f u ≠ f v

def cls {k : ℕ} (f : V → Fin k) (c : Fin k) : Finset V :=
  univ.filter fun v => f v = c

def Equitable (adj : V → V → Prop) {k : ℕ} (f : V → Fin k) : Prop :=
  Proper adj f ∧ ∀ c₁ c₂ : Fin k, (cls f c₁).card ≤ (cls f c₂).card + 1

def EquitableExact (adj : V → V → Prop) {k : ℕ} (s : ℕ) (f : V → Fin k) : Prop :=
  Proper adj f ∧ ∀ c : Fin k, (cls f c).card = s

def NearlyEq (adj : V → V → Prop) {k : ℕ} (s : ℕ) (f : V → Fin k) (cM cP : Fin k) : Prop :=
  Proper adj f ∧ cM ≠ cP ∧
  (cls f cM).card + 1 = s ∧
  (cls f cP).card = s + 1 ∧
  ∀ c : Fin k, c ≠ cM → c ≠ cP → (cls f c).card = s

lemma cls_update_eq {k : ℕ} (f : V → Fin k) (v : V) (c : Fin k) :
    cls (Function.update f v c) c = insert v (cls f c) := by
  ext x
  simp only [cls, mem_filter, mem_univ, true_and, mem_insert]
  by_cases h : x = v
  · subst h; simp
  · simp [h]

lemma cls_update_old {k : ℕ} (f : V → Fin k) (v : V) {c : Fin k} (hne : c ≠ f v) :
    cls (Function.update f v c) (f v) = (cls f (f v)).erase v := by
  ext x
  simp only [cls, mem_filter, mem_univ, true_and, mem_erase]
  by_cases h : x = v
  · subst h; simp [hne]
  · simp [h]

lemma cls_update_other {k : ℕ} (f : V → Fin k) (v : V) {c d : Fin k}
    (hdc : d ≠ c) (hdf : d ≠ f v) :
    cls (Function.update f v c) d = cls f d := by
  ext x
  simp only [cls, mem_filter, mem_univ, true_and]
  by_cases h : x = v
  · subst h; simp [hdc.symm, hdf.symm]
  · simp [h]

lemma proper_update {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    {k : ℕ} {f : V → Fin k} (hprop : Proper adj f) {v : V} {c : Fin k}
    (hfree : ∀ w ∈ cls f c, ¬ adj v w) :
    Proper adj (Function.update f v c) := by
  intro x y hxy heq
  by_cases hx : x = v
  · rw [hx] at heq hxy
    by_cases hy : y = v
    · rw [hy] at hxy; exact hirr v hxy
    · rw [Function.update_self, Function.update_of_ne hy] at heq
      exact hfree y (mem_filter.mpr ⟨mem_univ y, heq.symm⟩) hxy
  · by_cases hy : y = v
    · subst hy
      rw [Function.update_self, Function.update_of_ne hx] at heq
      exact hfree x (mem_filter.mpr ⟨mem_univ x, heq⟩) (hsym x y hxy)
    · rw [Function.update_of_ne hx, Function.update_of_ne hy] at heq
      exact hprop x y hxy heq

/-- Padding reduction: the divisible theorem (`|V| = s * (r + 1)`) implies the general theorem
with every color class of size `≤ ⌈|V| / (r + 1)⌉`. -/
theorem equitable_of_divisible (r : ℕ)
    (hdiv : ∀ (W : Type) [Fintype W] [DecidableEq W] (adjW : W → W → Prop),
      (∀ u v, adjW u v → adjW v u) → (∀ v, ¬ adjW v v) →
      (∀ v, (univ.filter (adjW v)).card ≤ r) →
      ∀ s : ℕ, Fintype.card W = s * (r + 1) →
      ∃ f : W → Fin (r + 1), EquitableExact adjW s f)
    {U : Type} [Fintype U] [DecidableEq U] (adj : U → U → Prop)
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    (hdeg : ∀ v, (univ.filter (adj v)).card ≤ r) :
    ∃ f : U → Fin (r + 1), Proper adj f ∧
      ∀ c : Fin (r + 1), (cls f c).card ≤ (Fintype.card U + r) / (r + 1) := by
  let k := r + 1
  let s := (Fintype.card U + r) / k
  have hkpos : 0 < k := Nat.succ_pos r
  have hle_sk : Fintype.card U ≤ s * k := by
    have hq := Nat.div_add_mod (Fintype.card U + r) k
    have hmod : (Fintype.card U + r) % k < k := Nat.mod_lt _ hkpos
    change Fintype.card U ≤ (Fintype.card U + r) / k * k
    rw [mul_comm]
    omega
  let pad := s * k - Fintype.card U
  let W := U ⊕ Fin pad
  let adjW : W → W → Prop := fun x y =>
    match x, y with
    | Sum.inl u, Sum.inl v => adj u v
    | _, _ => False
  have hsymW : ∀ x y : W, adjW x y → adjW y x := by
    intro x y h
    cases x <;> cases y <;> simp_all [adjW]
  have hirrW : ∀ x : W, ¬ adjW x x := by
    intro x
    cases x <;> simp [adjW, hirr]
  have hdegW : ∀ x : W, (univ.filter (adjW x)).card ≤ r := by
    intro x
    cases x with
    | inr k => simp [adjW]
    | inl u =>
      have hcard : (univ.filter (adjW (Sum.inl u))).card = (univ.filter (adj u)).card := by
        refine card_bij (fun y _ => match y with | Sum.inl v => v | Sum.inr _ => u) ?_ ?_ ?_
        · intro y hy
          cases y with
          | inl v => simpa [adjW] using hy
          | inr _ => simp [adjW] at hy
        · intro y1 h1 y2 h2 heq
          cases y1 with
          | inl v1 =>
            cases y2 with
            | inl v2 => exact congrArg Sum.inl heq
            | inr _ => simp [adjW] at h2
          | inr _ => simp [adjW] at h1
        · intro v hv
          exact ⟨Sum.inl v, by simpa [adjW] using hv, rfl⟩
      rw [hcard]
      exact hdeg u
  have hcardW : Fintype.card W = s * (r + 1) := by
    simp only [W, Fintype.card_sum, Fintype.card_fin, pad]
    dsimp only [k] at hle_sk ⊢
    omega
  obtain ⟨fW, hpropW, hszW⟩ := hdiv W adjW hsymW hirrW hdegW s hcardW
  refine ⟨fun u => fW (Sum.inl u), fun u v huv => hpropW (Sum.inl u) (Sum.inl v) huv, fun c => ?_⟩
  have hle : (cls (fun u => fW (Sum.inl u)) c).card ≤ (cls fW c).card := by
    refine card_le_card_of_injOn Sum.inl ?_ ?_
    · intro u hu
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    · intro u1 _ u2 _ h; exact Sum.inl.inj h
  exact hle.trans (le_of_eq (hszW c))

omit [DecidableEq V] in
/-- Base case: edgeless graph on `s * k` vertices has an exact equitable `k`-coloring. -/
lemma equitableExact_of_edgeless {k s : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card V = s * k)
    {adj : V → V → Prop} (hempty : ∀ u v, ¬ adj u v) :
    ∃ f : V → Fin k, EquitableExact adj s f := by
  let e : V ≃ Fin (s * k) := Fintype.equivFinOfCardEq hcard
  let f : V → Fin k := fun v => ⟨(e v).1 % k, Nat.mod_lt _ (by omega)⟩
  refine ⟨f, fun u v h => (hempty u v h).elim, fun c => ?_⟩
  have hbij : (cls f c).card = (univ.filter fun i : Fin (s * k) => i.1 % k = c.1).card := by
    refine card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      have hfv := (mem_filter.mp hv).2
      exact mem_filter.mpr ⟨mem_univ _, congrArg Fin.val hfv⟩
    · intro v1 _ v2 _ h; exact e.injective h
    · intro i hi
      refine ⟨e.symm i, mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩, e.apply_symm_apply i⟩
      simpa [f] using (mem_filter.mp hi).2
  rw [hbij]
  have hfin : (univ.filter fun i : Fin (s * k) => i.1 % k = c.1).card = s := by
    refine (card_bij (fun i _ => (⟨i.1 / k, by
        have := i.2
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr this⟩ : Fin s)) ?_ ?_ ?_).trans
      (Fintype.card_fin s)
    · intro _ _; exact mem_univ _
    · intro i1 h1 i2 h2 heq
      have hm1 : i1.1 % k = c.1 := (mem_filter.mp h1).2
      have hm2 : i2.1 % k = c.1 := (mem_filter.mp h2).2
      have hd : i1.1 / k = i2.1 / k := congrArg Fin.val heq
      apply Fin.ext
      have h1' := Nat.div_add_mod i1.1 k
      have h2' := Nat.div_add_mod i2.1 k
      nlinarith
    · intro j _
      have hlt : j.1 * k + c.1 < s * k := by
        have hj := j.2; have hc := c.2; nlinarith
      refine ⟨⟨j.1 * k + c.1, hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext ?_⟩
      · have : (j.1 * k + c.1) % k = c.1 % k := Nat.mul_add_mod_self_right j.1 k c.1
        rw [this, Nat.mod_eq_of_lt c.2]
      · change (j.1 * k + c.1) / k = j.1
        have : (j.1 * k + c.1) / k = j.1 + c.1 / k := by
          rw [mul_comm, Nat.mul_add_div (by omega : 0 < k)]
        rw [this, Nat.div_eq_of_lt c.2, add_zero]
  exact hfin

/-- Movability: `v` has no neighbor in color class `c`. -/
def Movable (adj : V → V → Prop) {k : ℕ} (f : V → Fin k) (v : V) (c : Fin k) : Prop :=
  ∀ w ∈ cls f c, ¬ adj v w

/-- Directed edge `c1 -> c2` in the auxiliary digraph `H(G, f)`. -/
def HAdj (adj : V → V → Prop) {k : ℕ} (f : V → Fin k) (c1 c2 : Fin k) : Prop :=
  ∃ v ∈ cls f c1, Movable adj f v c2

/-- Reachability to `cM` in `H(G, f)` via an explicit `Nodup` list ending at `c`. -/
def Accessible (adj : V → V → Prop) {k : ℕ} (f : V → Fin k) (cM c : Fin k) : Prop :=
  ∃ l : List (Fin k),
    (cM :: l).Nodup ∧
    (∀ i : ℕ, (hi : i < l.length) → HAdj adj f (l[i]) ((cM :: l)[i]'(by simp; omega))) ∧
    ((cM :: l)[l.length]'(by simp)) = c

omit [DecidableEq V] in
lemma accessible_self {adj : V → V → Prop} {k : ℕ} {f : V → Fin k} {cM : Fin k} :
    Accessible adj f cM cM :=
  ⟨[], by simp, fun _ hi => by simp at hi, by simp⟩

omit [DecidableEq V] in
lemma accessible_step {adj : V → V → Prop} {k : ℕ} {f : V → Fin k} {cM c c' : Fin k}
    (hacc : Accessible adj f cM c) (he : HAdj adj f c' c) :
    Accessible adj f cM c' := by
  by_cases hc' : Accessible adj f cM c'
  · exact hc'
  obtain ⟨l, hnd, hstep, hlast⟩ := hacc
  have hc'_nmem : c' ∉ cM :: l := by
    intro hmem
    apply hc'
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
    let l' := l.take idx
    have hl'_len : l'.length = idx := by
      have : idx ≤ l.length := by simp at hidx_lt; omega
      simp [l', List.length_take, Nat.min_eq_left this]
    refine ⟨l', (List.Sublist.cons_cons cM (List.take_sublist idx l)).nodup hnd, ?_, ?_⟩
    · intro i hi
      have hi_l : i < l.length := by simp [hl'_len] at hi; simp at hidx_lt; omega
      have hs := hstep i hi_l
      have h1 : l'[i] = l[i] := by simp [l', List.getElem_take]
      have h2 : (cM :: l')[i]'(by simp; omega) = (cM :: l)[i]'(by simp; omega) := by
        cases i with
        | zero => simp
        | succ j => simp [l', List.getElem_take]
      simpa [h1, h2] using hs
    · cases idx with
      | zero => simpa [l', hl'_len] using hidx_eq
      | succ j =>
        simp only [hl'_len, List.getElem_cons_succ, l', List.getElem_take]
        simpa [List.getElem_cons_succ] using hidx_eq
  refine ⟨l ++ [c'], ?_, ?_, ?_⟩
  · rw [← List.cons_append, List.nodup_append]
    exact ⟨hnd, List.nodup_singleton c', fun x hx y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact fun h => hc'_nmem (h ▸ hx)⟩
  · intro i hi
    have hi' : i < l.length + 1 := by simpa using hi
    by_cases hlt : i < l.length
    · have hs := hstep i hlt
      have h1 : (l ++ [c'])[i] = l[i] := List.getElem_append_left hlt
      have h2 : (cM :: (l ++ [c']))[i]'(by simp; omega) = (cM :: l)[i]'(by simp; omega) := by
        have hc : cM :: (l ++ [c']) = (cM :: l) ++ [c'] := by simp
        simp only [hc]; exact List.getElem_append_left (by simp; omega)
      simpa [h1, h2] using hs
    · have hieq : i = l.length := by omega
      subst hieq
      have h1 : (l ++ [c'])[l.length]'(by simp) = c' := by simp
      have h2 : (cM :: (l ++ [c']))[l.length]'(by simp) = (cM :: l)[l.length]'(by simp) := by
        have hc : cM :: (l ++ [c']) = (cM :: l) ++ [c'] := by simp
        simp only [hc]; exact List.getElem_append_left (by simp)
      rw [h1, h2, hlast]; exact he
  · simp [List.getElem_append_right]

/-- Helper: shifting along a `Nodup` path from `cM` (`size = s - 1`) to `cP` (`size = s + 1`)
yields an exact equitable coloring (`all classes size = s`). -/
lemma equitableExact_of_path {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    {k s : ℕ} :
    ∀ (l : List (Fin k)) (cM : Fin k) (f : V → Fin k),
      Proper adj f →
      (cM :: l).Nodup →
      (cls f cM).card + 1 = s →
      (∀ c ∈ l, c ≠ ((cM :: l)[l.length]'(by simp)) → (cls f c).card = s) →
      (cls f ((cM :: l)[l.length]'(by simp))).card = s + 1 →
      (∀ c : Fin k, c ∉ cM :: l → (cls f c).card = s) →
      (∀ i : ℕ, (hi : i < l.length) → HAdj adj f (l[i]) ((cM :: l)[i]'(by simp; omega))) →
      ∃ f' : V → Fin k, EquitableExact adj s f' := by
  intro l
  induction l with
  | nil =>
    intro cM f _ _ hM _ hP _ _
    simp only [List.length_nil, List.getElem_cons_zero] at hP
    omega
  | cons c1 rest ih =>
    intro cM f hprop hnd hM hmid hP hout hstep
    have hstep0 := hstep 0 (by simp)
    simp only [List.getElem_cons_zero] at hstep0
    obtain ⟨v, hv, hvfree⟩ := hstep0
    have hfv : f v = c1 := (mem_filter.mp hv).2
    have hnd_cons := List.nodup_cons.mp hnd
    have hcM_ne_c1 : cM ≠ c1 := fun h => hnd_cons.1 (by simp [h])
    let f1 : V → Fin k := Function.update f v cM
    have hf1_prop : Proper adj f1 := proper_update hsym hirr hprop hvfree
    have hother_eq : ∀ d : Fin k, d ≠ cM → d ≠ c1 → cls f1 d = cls f d := fun d h1 h2 =>
      cls_update_other f v h1 (by rw [hfv]; exact h2)
    have hcM_sz : (cls f1 cM).card = s := by
      have hv_nmem : v ∉ cls f cM := by
        simp only [cls, mem_filter, mem_univ, true_and]; rw [hfv]; exact hcM_ne_c1.symm
      rw [show cls f1 cM = insert v (cls f cM) from cls_update_eq f v cM,
        card_insert_of_notMem hv_nmem, hM]
    have hc1_er : cls f1 c1 = (cls f c1).erase v := by
      simpa [f1, hfv] using cls_update_old f v (by rw [hfv]; exact hcM_ne_c1)
    cases rest with
    | nil =>
      refine ⟨f1, hf1_prop, fun d => ?_⟩
      by_cases h1 : d = cM
      · subst h1; exact hcM_sz
      · by_cases h2 : d = c1
        · subst h2
          simp only [List.length_cons, List.length_nil, List.getElem_cons_succ,
            List.getElem_cons_zero] at hP
          rw [hc1_er]
          have := card_erase_add_one hv
          omega
        · rw [hother_eq d h1 h2]
          exact hout d (by
            intro hm
            rcases List.mem_cons.mp hm with rfl | hm
            · exact h1 rfl
            · exact h2 (List.mem_singleton.mp hm))
    | cons c2 rest2 =>
      have hc1_ne_last : c1 ≠ (cM :: c1 :: c2 :: rest2)[(c1 :: c2 :: rest2).length]'(by simp) := by
        intro heq
        have hmem_l : (c2 :: rest2)[rest2.length]'(by simp) ∈ c2 :: rest2 :=
          List.getElem_mem (by simp)
        have hlast_eq : (cM :: c1 :: c2 :: rest2)[(c1 :: c2 :: rest2).length]'(by simp) =
            (c2 :: rest2)[rest2.length]'(by simp) := by simp
        rw [hlast_eq] at heq
        exact (List.nodup_cons.mp hnd_cons.2).1 (heq ▸ hmem_l)
      have hc1_old_sz : (cls f c1).card = s := hmid c1 (by simp) hc1_ne_last
      have hc1_new_sz : (cls f1 c1).card + 1 = s := by
        rw [hc1_er, card_erase_add_one hv, hc1_old_sz]
      have hlast_eq2 : (c1 :: c2 :: rest2)[(c2 :: rest2).length]'(by simp) =
          (cM :: c1 :: c2 :: rest2)[(c1 :: c2 :: rest2).length]'(by simp) := by simp
      refine ih c1 f1 hf1_prop hnd_cons.2 hc1_new_sz ?_ ?_ ?_ ?_
      · intro c hc hne_last
        have hncM : c ≠ cM := fun h => hnd_cons.1 (h ▸ List.mem_cons_of_mem c1 hc)
        have hnc1 : c ≠ c1 := fun h => (List.nodup_cons.mp hnd_cons.2).1 (h ▸ hc)
        rw [hother_eq c hncM hnc1]
        exact hmid c (List.mem_cons_of_mem c1 hc) (by rwa [← hlast_eq2])
      · rw [hlast_eq2]
        have hmem_l : (c2 :: rest2)[rest2.length]'(by simp) ∈ c2 :: rest2 :=
          List.getElem_mem (by simp)
        have hl_eq : (cM :: c1 :: c2 :: rest2)[(c1 :: c2 :: rest2).length]'(by simp) =
            (c2 :: rest2)[rest2.length]'(by simp) := by simp
        have hne_M : (c2 :: rest2)[rest2.length]'(by simp) ≠ cM := fun h =>
          hnd_cons.1 (h ▸ List.mem_cons_of_mem c1 hmem_l)
        have hne_1 : (c2 :: rest2)[rest2.length]'(by simp) ≠ c1 := fun h =>
          (List.nodup_cons.mp hnd_cons.2).1 (h ▸ hmem_l)
        rw [hl_eq, hother_eq _ hne_M hne_1]
        simpa [hl_eq] using hP
      · intro c hc
        by_cases hM_eq : c = cM
        · subst hM_eq; exact hcM_sz
        · have hnc1 : c ≠ c1 := fun h => hc (by simp [h])
          rw [hother_eq c hM_eq hnc1]
          exact hout c (by intro hm; rcases List.mem_cons.mp hm with rfl | hm; exact hM_eq rfl; exact hc hm)
      · intro i hi
        have hs := hstep (i + 1) (by simpa using hi)
        simp only [List.getElem_cons_succ] at hs
        obtain ⟨w, hw, hwfree⟩ := hs
        have hri_neM : (c2 :: rest2)[i] ≠ cM := fun h =>
          hnd_cons.1 (h ▸ List.mem_cons_of_mem c1 (List.getElem_mem hi))
        have hri_ne1 : (c2 :: rest2)[i] ≠ c1 := fun h =>
          (List.nodup_cons.mp hnd_cons.2).1 (h ▸ List.getElem_mem hi)
        refine ⟨w, by rwa [hother_eq _ hri_neM hri_ne1], ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hwfree ⊢
          intro z hz
          rw [hc1_er] at hz
          exact hwfree z (mem_of_mem_erase hz)
        | succ j =>
          simp only [List.getElem_cons_succ] at hwfree ⊢
          have hj : j < (c2 :: rest2).length := by simp at hi ⊢; omega
          have hrj_neM : (c2 :: rest2)[j] ≠ cM := fun h =>
            hnd_cons.1 (h ▸ List.mem_cons_of_mem c1 (List.getElem_mem hj))
          have hrj_ne1 : (c2 :: rest2)[j] ≠ c1 := fun h =>
            (List.nodup_cons.mp hnd_cons.2).1 (h ▸ List.getElem_mem hj)
          intro z hz
          rw [hother_eq _ hrj_neM hrj_ne1] at hz
          exact hwfree z hz

/-- **Lemma 2.1 (Kierstead-Kostochka 2008):** If `cP` is accessible from `cM` in `H(G, f)`,
then `G` has an exact equitable coloring. -/
theorem lemma_2_1 {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    {k s : ℕ} {f : V → Fin k} {cM cP : Fin k}
    (hne : NearlyEq adj s f cM cP) (hacc : Accessible adj f cM cP) :
    ∃ f' : V → Fin k, EquitableExact adj s f' := by
  obtain ⟨hprop, hcne, hM, hP, hmid⟩ := hne
  obtain ⟨l, hnd, hstep, hlast⟩ := hacc
  exact equitableExact_of_path hsym hirr l cM f hprop hnd hM
    (fun c hc hne_last => by
      have hc_ne_M : c ≠ cM := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hc)
      have hc_ne_P : c ≠ cP := by rwa [← hlast]
      exact hmid c hc_ne_M hc_ne_P)
    (by rwa [hlast])
    (fun c hc => by
      have hc_ne_M : c ≠ cM := fun h => hc (by simp [h])
      have hc_ne_P : c ≠ cP := fun h => hc (by
        rw [h, ← hlast]; exact List.getElem_mem (by simp))
      exact hmid c hc_ne_M hc_ne_P)
    hstep

/-- Convert an edge-minimal counterexample (`G - xy` equitably colored) into a nearly equitable
coloring of `G`. -/
lemma exists_nearlyEq_of_minus_edge {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    {r s : ℕ} (hdeg : ∀ v, (univ.filter (adj v)).card ≤ r)
    {x0 y0 : V} (hxy : adj x0 y0)
    {f0 : V → Fin (r + 1)}
    (hf0_sz : ∀ c, (cls f0 c).card = s)
    (hf0_prop : ∀ u v, adj u v → ¬((u = x0 ∧ v = y0) ∨ (u = y0 ∧ v = x0)) → f0 u ≠ f0 v) :
    (∃ f : V → Fin (r + 1), EquitableExact adj s f) ∨
      ∃ (f : V → Fin (r + 1)) (cM cP : Fin (r + 1)), NearlyEq adj s f cM cP := by
  by_cases hcol : f0 x0 ≠ f0 y0
  · left
    refine ⟨f0, fun u v huv => ?_, hf0_sz⟩
    by_cases he : (u = x0 ∧ v = y0) ∨ (u = y0 ∧ v = x0)
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcol
      · exact hcol.symm
    · exact hf0_prop u v huv he
  · push Not at hcol
    -- Find a color cP with no neighbor of x0
    let used : Finset (Fin (r + 1)) := (univ.filter (adj x0)).image f0
    have hused_lt : used.card < (univ : Finset (Fin (r + 1))).card := by
      calc used.card ≤ (univ.filter (adj x0)).card := card_image_le
        _ ≤ r := hdeg x0
        _ < r + 1 := Nat.lt_succ_self r
        _ = (univ : Finset (Fin (r + 1))).card := by simp
    obtain ⟨cP, _, hcP_not⟩ := exists_mem_notMem_of_card_lt_card hused_lt
    have hcP_ne : cP ≠ f0 x0 := by
      intro heq
      apply hcP_not
      refine mem_image.mpr ⟨y0, mem_filter.mpr ⟨mem_univ y0, hxy⟩, ?_⟩
      rw [← hcol, heq]
    have hfree : ∀ w ∈ cls f0 cP, ¬ adj x0 w := by
      intro w hw hadj
      exact hcP_not (mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hadj⟩, (mem_filter.mp hw).2⟩)
    let f : V → Fin (r + 1) := Function.update f0 x0 cP
    have hf_prop : Proper adj f := by
      intro u v huv heq
      by_cases hu : u = x0
      · rw [hu] at huv heq
        by_cases hv : v = x0
        · rw [hv] at huv; exact hirr x0 huv
        · dsimp only [f] at heq
          rw [Function.update_self, Function.update_of_ne hv] at heq
          exact hfree v (mem_filter.mpr ⟨mem_univ v, heq.symm⟩) huv
      · by_cases hv : v = x0
        · subst hv
          dsimp only [f] at heq
          rw [Function.update_self, Function.update_of_ne hu] at heq
          exact hfree u (mem_filter.mpr ⟨mem_univ u, heq⟩) (hsym u v huv)
        · dsimp only [f] at heq
          rw [Function.update_of_ne hu, Function.update_of_ne hv] at heq
          have hne_e : ¬((u = x0 ∧ v = y0) ∨ (u = y0 ∧ v = x0)) := by simp [hu, hv]
          exact hf0_prop u v huv hne_e heq
    have hx0_mem : x0 ∈ cls f0 (f0 x0) := mem_filter.mpr ⟨mem_univ x0, rfl⟩
    have hx0_nmem : x0 ∉ cls f0 cP := by
      simp only [cls, mem_filter, mem_univ, true_and]; exact hcP_ne.symm
    right
    refine ⟨f, f0 x0, cP, hf_prop, hcP_ne.symm, ?_, ?_, ?_⟩
    · rw [show cls f (f0 x0) = (cls f0 (f0 x0)).erase x0 from cls_update_old f0 x0 hcP_ne,
        card_erase_add_one hx0_mem, hf0_sz (f0 x0)]
    · rw [show cls f cP = insert x0 (cls f0 cP) from cls_update_eq f0 x0 cP,
        card_insert_of_notMem hx0_nmem, hf0_sz cP]
    · intro c hc1 hc2
      rw [cls_update_other f0 x0 hc2 hc1, hf0_sz c]

/-- **Lemma 2.2 (Kierstead-Kostochka 2008, `A`-side solo counting):**
Given a nearly equitable coloring `f` with accessible family `A` (`cM ∈ A`, `cP ∉ A`,
`m = |A| - 1`, `q = r - m = |B_cls|`), if `W ∈ A` has no solo vertex (wrt `B`) movable to any
class in `A \ {W}`, then `|W \ S| ≥ 1` and `q + 1 ≤ m`. Also every `y ∈ B` is solo in at least
`(m - q + 2) + d_B(y)` classes of `A`. -/
theorem lemma_2_2 {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u)
    {r s : ℕ} {f : V → Fin (r + 1)} {cM cP : Fin (r + 1)}
    (hne : NearlyEq adj s f cM cP)
    (hdeg : ∀ v, (univ.filter (adj v)).card ≤ r)
    (hno_acc : ¬ Accessible adj f cM cP)
    {W : Fin (r + 1)} (hWA : Accessible adj f cM W)
    (hWs : (cls f W).card = s)
    (hno_mov : ∀ z ∈ cls f W,
      (∃ y : V, ¬ Accessible adj f cM (f y) ∧ (cls f W).filter (adj y) = {z}) →
      ∀ U : Fin (r + 1), Accessible adj f cM U → U ≠ W → ¬ Movable adj f z U) :
    let A : Finset (Fin (r + 1)) := univ.filter (Accessible adj f cM)
    let Bcls : Finset (Fin (r + 1)) := univ \ A
    let B : Finset V := univ.filter fun y => f y ∈ Bcls
    let S : Finset V := (cls f W).filter fun z => ∃ y ∈ B, (cls f W).filter (adj y) = {z}
    let D : Finset V := cls f W \ S
    let m := A.card - 1
    let q := Bcls.card
    1 ≤ D.card ∧ q + 1 ≤ m ∧
    ∀ y ∈ B, (m + 2) + (B.filter (adj y)).card ≤
      q + (A.filter fun U => ((cls f U).filter (adj y)).card = 1).card := by
  dsimp only
  obtain ⟨_, _, hM, hP, hmid⟩ := hne
  let A : Finset (Fin (r + 1)) := univ.filter (Accessible adj f cM)
  let Bcls : Finset (Fin (r + 1)) := univ \ A
  let B : Finset V := univ.filter fun y => f y ∈ Bcls
  let S : Finset V := (cls f W).filter fun z => ∃ y ∈ B, (cls f W).filter (adj y) = {z}
  let D : Finset V := cls f W \ S
  have hsum_AQ : A.card + Bcls.card = r + 1 := by
    have := card_sdiff_add_card_eq_card (subset_univ A)
    simp only [card_univ, Fintype.card_fin] at this
    change Bcls.card + A.card = r + 1 at this
    omega
  have hcM_A : cM ∈ A := mem_filter.mpr ⟨mem_univ cM, accessible_self⟩
  have hcP_B : cP ∈ Bcls := mem_sdiff.mpr ⟨mem_univ cP, fun h => hno_acc (mem_filter.mp h).2⟩
  have hA_pos : 1 ≤ A.card := card_pos.mpr ⟨cM, hcM_A⟩
  have hB_card : B.card = Bcls.card * s + 1 := by
    have hBeq : B.card = ∑ U ∈ Bcls, (cls f U).card := by
      rw [← card_biUnion]
      · congr 1; ext v; simp [B, cls]
      · intro c1 _ c2 _ hcne
        exact disjoint_left.mpr fun v h1 h2 => hcne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hBeq, ← add_sum_erase Bcls (fun U => (cls f U).card) hcP_B, hP]
    have hrest : ∑ U ∈ Bcls.erase cP, (cls f U).card = (Bcls.erase cP).card * s := by
      calc ∑ U ∈ Bcls.erase cP, (cls f U).card
          = ∑ _U ∈ Bcls.erase cP, s := sum_congr rfl fun U hU => by
            have hneP : U ≠ cP := (mem_erase.mp hU).1
            have hneM : U ≠ cM := fun h => (mem_sdiff.mp (mem_of_mem_erase hU)).2 (h ▸ hcM_A)
            exact hmid U hneM hneP
        _ = (Bcls.erase cP).card * s := by simp
    rw [hrest]
    have := card_erase_add_one hcP_B
    have : (Bcls.erase cP).card * s + s = Bcls.card * s := by rw [← this]; ring
    omega
  -- Every y ∈ B hits every U ∈ A
  have hhit_A : ∀ y ∈ B, ∀ U ∈ A, 1 ≤ ((cls f U).filter (adj y)).card := by
    intro y hy U hU
    by_contra h0
    have hfree : Movable adj f y U := by
      intro w hw hadj
      have hpos : 1 ≤ ((cls f U).filter (adj y)).card :=
        card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hadj⟩⟩
      omega
    have hacc_y : Accessible adj f cM (f y) :=
      accessible_step (mem_filter.mp hU).2 ⟨y, mem_filter.mpr ⟨mem_univ y, rfl⟩, hfree⟩
    exact (mem_sdiff.mp (mem_filter.mp hy).2).2 (mem_filter.mpr ⟨mem_univ (f y), hacc_y⟩)
  -- Solo vertices z ∈ S have deg_B(z) ≤ q
  have hS_degB : ∀ z ∈ S, (B.filter (adj z)).card ≤ Bcls.card := by
    intro z hz
    have ⟨hzW, y, hyB, hyuniq⟩ := mem_filter.mp hz
    have hhit_other : ∀ U ∈ A.erase W, 1 ≤ ((cls f U).filter (adj z)).card := by
      intro U hU
      have hneW : U ≠ W := (mem_erase.mp hU).1
      have hUA : Accessible adj f cM U := (mem_filter.mp (mem_of_mem_erase hU)).2
      have hnm := hno_mov z hzW
        ⟨y, fun ha => (mem_sdiff.mp (mem_filter.mp hyB).2).2 (mem_filter.mpr ⟨mem_univ _, ha⟩), hyuniq⟩
        U hUA hneW
      by_contra h0
      apply hnm
      intro w hw hadj
      have := card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hadj⟩⟩
      omega
    have hdegA : A.card - 1 ≤ (univ.filter (fun w => f w ∈ A ∧ adj z w)).card := by
      have hsub : A.erase W ⊆ (univ.filter (fun w => f w ∈ A ∧ adj z w)).image f := by
        intro U hU
        have hpos := hhit_other U hU
        obtain ⟨w, hw⟩ := card_pos.mp hpos
        have ⟨hwU, hadj⟩ := mem_filter.mp hw
        exact mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ w,
          ⟨by rw [(mem_filter.mp hwU).2]; exact mem_of_mem_erase hU, hadj⟩⟩, (mem_filter.mp hwU).2⟩
      have := (card_le_card hsub).trans card_image_le
      rwa [card_erase_of_mem (mem_filter.mpr ⟨mem_univ W, hWA⟩)] at this
    have hdisj : Disjoint (B.filter (adj z)) (univ.filter (fun w => f w ∈ A ∧ adj z w)) := by
      refine disjoint_left.mpr fun w h1 h2 => ?_
      exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h1).1).2).2 (mem_filter.mp h2).2.1
    have hsub_all : B.filter (adj z) ∪ univ.filter (fun w => f w ∈ A ∧ adj z w) ⊆
        univ.filter (adj z) := by
      intro w hw
      rcases mem_union.mp hw with h1 | h2
      · exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp h1).2⟩
      · exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp h2).2.2⟩
    have hle := (card_le_card hsub_all).trans (hdeg z)
    rw [card_union_of_disjoint hdisj] at hle
    omega
  -- Double count E(W, B)
  let B1 : Finset V := B.filter fun y => ((cls f W).filter (adj y)).card = 1
  have hB1_le : B1.card ≤ Bcls.card * S.card := by
    let E1 : Finset (V × V) := (B1 ×ˢ S).filter fun p => adj p.1 p.2
    have h1 : E1.card = B1.card := by
      have : E1.card = ∑ y ∈ B1, (S.filter (adj y)).card := by
        simp only [E1, card_eq_sum_ones, sum_filter, sum_product]
      rw [this]
      calc ∑ y ∈ B1, (S.filter (adj y)).card
          = ∑ _y ∈ B1, 1 := sum_congr rfl fun y hy => by
            have hyB : y ∈ B := (mem_filter.mp hy).1
            have hc1 : ((cls f W).filter (adj y)).card = 1 := (mem_filter.mp hy).2
            obtain ⟨z, hz_eq⟩ := card_eq_one.mp hc1
            have hz_mem : z ∈ (cls f W).filter (adj y) := by rw [hz_eq]; exact mem_singleton_self z
            have hzS : z ∈ S := mem_filter.mpr ⟨(mem_filter.mp hz_mem).1, ⟨y, hyB, hz_eq⟩⟩
            have hfeq : S.filter (adj y) = {z} := by
              ext w; constructor
              · intro hw
                have : w ∈ (cls f W).filter (adj y) :=
                  mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hw).1).1, (mem_filter.mp hw).2⟩
                rwa [hz_eq] at this
              · intro hw
                rw [mem_singleton.mp hw]
                exact mem_filter.mpr ⟨hzS, (mem_filter.mp hz_mem).2⟩
            rw [hfeq, card_singleton]
        _ = B1.card := by simp
    have h2 : E1.card ≤ Bcls.card * S.card := by
      have : E1.card = ∑ z ∈ S, (B1.filter (fun y => adj y z)).card := by
        simp only [E1, card_eq_sum_ones, sum_filter, sum_product_right]
      rw [this]
      calc ∑ z ∈ S, (B1.filter (fun y => adj y z)).card
          ≤ ∑ _z ∈ S, Bcls.card := sum_le_sum fun z hz => by
            have hsub : B1.filter (fun y => adj y z) ⊆ B.filter (adj z) := fun y hy =>
              mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1, hsym y z (mem_filter.mp hy).2⟩
            exact (card_le_card hsub).trans (hS_degB z hz)
        _ = Bcls.card * S.card := by simp [mul_comm]
    omega
  let EWB : Finset (V × V) := (B ×ˢ cls f W).filter fun p => adj p.1 p.2
  have hE_lb : 2 * B.card ≤ EWB.card + B1.card := by
    have hsum : EWB.card = ∑ y ∈ B, ((cls f W).filter (adj y)).card := by
      simp only [EWB, card_eq_sum_ones, sum_filter, sum_product]
    rw [hsum]
    have hterm : ∀ y ∈ B, 2 ≤ ((cls f W).filter (adj y)).card + if y ∈ B1 then 1 else 0 := by
      intro y hy
      have hge1 := hhit_A y hy W (mem_filter.mpr ⟨mem_univ W, hWA⟩)
      by_cases hy1 : y ∈ B1
      · rw [if_pos hy1]; omega
      · rw [if_neg hy1]
        have hne1 : ((cls f W).filter (adj y)).card ≠ 1 := fun h => hy1 (mem_filter.mpr ⟨hy, h⟩)
        omega
    have := sum_le_sum hterm
    rw [sum_add_distrib, ← sum_filter] at this
    simp only [sum_const, smul_eq_mul, mul_one] at this
    have hfilt_eq : B.filter (· ∈ B1) = B1 := by ext y; simp [B1]
    rw [hfilt_eq] at this
    omega
  have hE_ub : EWB.card ≤ Bcls.card * S.card + r * D.card := by
    have hsum : EWB.card = ∑ z ∈ cls f W, (B.filter (adj z)).card := by
      have : EWB.card = ∑ z ∈ cls f W, (B.filter (fun y => adj y z)).card := by
        simp only [EWB, card_eq_sum_ones, sum_filter, sum_product_right]
      rw [this]
      refine sum_congr rfl fun z _ => by
        congr 1; ext y; simp only [mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hsym y z h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hsym z y h2⟩⟩
    rw [hsum]
    have hdisj : Disjoint S D := disjoint_sdiff
    have hunion : S ∪ D = cls f W := union_sdiff_of_subset (filter_subset _ _)
    rw [← hunion, sum_union hdisj]
    have h1 : ∑ z ∈ S, (B.filter (adj z)).card ≤ Bcls.card * S.card := by
      calc ∑ z ∈ S, (B.filter (adj z)).card
          ≤ ∑ _z ∈ S, Bcls.card := sum_le_sum hS_degB
        _ = Bcls.card * S.card := by simp [mul_comm]
    have h2 : ∑ z ∈ D, (B.filter (adj z)).card ≤ r * D.card := by
      calc ∑ z ∈ D, (B.filter (adj z)).card
          ≤ ∑ _z ∈ D, r := sum_le_sum fun z _ =>
            (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hdeg z)
        _ = r * D.card := by simp [mul_comm]
    omega
  have hSD : S.card + D.card = s := by
    have := card_sdiff_add_card_eq_card (filter_subset (fun z => ∃ y ∈ B, (cls f W).filter (adj y) = {z}) (cls f W))
    change D.card + S.card = (cls f W).card at this
    rw [hWs] at this
    omega
  have hkey : Bcls.card * D.card + 2 ≤ (A.card - 1) * D.card := by
    have hr_eq : r = (A.card - 1) + Bcls.card := by omega
    have hE_ub' : EWB.card ≤ Bcls.card * S.card + ((A.card - 1) + Bcls.card) * D.card := by
      have : r * D.card = ((A.card - 1) + Bcls.card) * D.card := congrArg (· * D.card) hr_eq
      omega
    have hBs : B.card = Bcls.card * S.card + Bcls.card * D.card + 1 := by
      rw [hB_card, ← hSD]; ring
    nlinarith
  have hD_pos : 1 ≤ D.card := by
    by_contra h0
    have : D.card = 0 := by omega
    rw [this] at hkey; simp at hkey
  have hqm : Bcls.card + 1 ≤ A.card - 1 := by
    nlinarith
  refine ⟨hD_pos, hqm, fun y hy => ?_⟩
  -- Every y ∈ B is solo in at least (m - q + 2) + d_B(y) classes of A
  let soloA := A.filter fun U => ((cls f U).filter (adj y)).card = 1
  have hdeg_split : (B.filter (adj y)).card + ∑ U ∈ A, ((cls f U).filter (adj y)).card ≤ r := by
    have hsumA : ∑ U ∈ A, ((cls f U).filter (adj y)).card =
        (univ.filter (fun w => f w ∈ A ∧ adj y w)).card := by
      rw [← card_biUnion]
      · congr 1; ext w; simp [cls]
      · intro c1 _ c2 _ hcne
        exact disjoint_left.mpr fun w h1 h2 =>
          hcne ((mem_filter.mp (mem_filter.mp h1).1).2.symm.trans (mem_filter.mp (mem_filter.mp h2).1).2)
    rw [hsumA]
    have hdisj : Disjoint (B.filter (adj y)) (univ.filter (fun w => f w ∈ A ∧ adj y w)) :=
      disjoint_left.mpr fun w h1 h2 =>
        (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h1).1).2).2 (mem_filter.mp h2).2.1
    have hsub : B.filter (adj y) ∪ univ.filter (fun w => f w ∈ A ∧ adj y w) ⊆ univ.filter (adj y) := by
      intro w hw
      rcases mem_union.mp hw with h1 | h2
      · exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp h1).2⟩
      · exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp h2).2.2⟩
    have := (card_le_card hsub).trans (hdeg y)
    rwa [card_union_of_disjoint hdisj] at this
  have hsum_lb : 2 * A.card ≤ (∑ U ∈ A, ((cls f U).filter (adj y)).card) + soloA.card := by
    have hterm : ∀ U ∈ A, 2 ≤ ((cls f U).filter (adj y)).card + if U ∈ soloA then 1 else 0 := by
      intro U hU
      have hge1 := hhit_A y hy U hU
      by_cases h1 : U ∈ soloA
      · rw [if_pos h1]; omega
      · rw [if_neg h1]
        have hne1 : ((cls f U).filter (adj y)).card ≠ 1 := fun h => h1 (mem_filter.mpr ⟨hU, h⟩)
        omega
    have := sum_le_sum hterm
    rw [sum_add_distrib, ← sum_filter] at this
    simp only [sum_const, smul_eq_mul, mul_one] at this
    have hfeq : A.filter (· ∈ soloA) = soloA := by ext U; simp [soloA]
    rw [hfeq] at this
    omega
  change (A.card - 1 + 2) + (B.filter (adj y)).card ≤ Bcls.card + soloA.card
  omega

end E19KK2008

namespace E19KK2008

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `cP` is not accessible, then `|A| ≥ 2` (since `A = {cM}` gives `r*s + 1 ≤ r*(s-1)`). -/
theorem acc_card_ge_two {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u)
    {r s : ℕ} {f : V → Fin (r + 1)} {cM cP : Fin (r + 1)}
    (hne : NearlyEq adj s f cM cP)
    (hdeg : ∀ v, (univ.filter (adj v)).card ≤ r)
    (hno_acc : ¬ Accessible adj f cM cP) :
    2 ≤ (univ.filter (Accessible adj f cM)).card := by
  obtain ⟨_, _, hM, hP, hmid⟩ := hne
  let A : Finset (Fin (r + 1)) := univ.filter (Accessible adj f cM)
  have hcM_A : cM ∈ A := mem_filter.mpr ⟨mem_univ cM, accessible_self⟩
  have hpos : 1 ≤ A.card := card_pos.mpr ⟨cM, hcM_A⟩
  by_contra hlt
  have hA_eq : A = {cM} := by
    have hc1 : A.card = 1 := by
      have : A.card < 2 := Nat.lt_of_not_ge hlt
      omega
    obtain ⟨a, ha⟩ := card_eq_one.mp hc1
    have hmem : cM ∈ ({a} : Finset (Fin (r + 1))) := ha ▸ hcM_A
    rw [← mem_singleton.mp hmem] at ha
    exact ha
  let Bcls : Finset (Fin (r + 1)) := univ \ A
  let B : Finset V := univ.filter fun y => f y ∈ Bcls
  have hBcls_card : Bcls.card = r := by
    have := card_sdiff_add_card_eq_card (subset_univ A)
    simp only [card_univ, Fintype.card_fin] at this
    change Bcls.card + A.card = r + 1 at this
    rw [hA_eq, card_singleton] at this
    omega
  have hcP_B : cP ∈ Bcls := mem_sdiff.mpr ⟨mem_univ cP, fun h => hno_acc (mem_filter.mp h).2⟩
  have hB_card : B.card = r * s + 1 := by
    have hBeq : B.card = ∑ U ∈ Bcls, (cls f U).card := by
      rw [← card_biUnion]
      · congr 1; ext v; simp [B, cls]
      · intro c1 _ c2 _ hcne'
        exact disjoint_left.mpr fun v h1 h2 => hcne' ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hBeq, ← add_sum_erase Bcls (fun U => (cls f U).card) hcP_B, hP]
    have hrest : ∑ U ∈ Bcls.erase cP, (cls f U).card = (Bcls.erase cP).card * s := by
      calc ∑ U ∈ Bcls.erase cP, (cls f U).card
          = ∑ _U ∈ Bcls.erase cP, s := sum_congr rfl fun U hU => by
            have hneP : U ≠ cP := (mem_erase.mp hU).1
            have hneM : U ≠ cM := fun h => (mem_sdiff.mp (mem_of_mem_erase hU)).2 (h ▸ hcM_A)
            exact hmid U hneM hneP
        _ = (Bcls.erase cP).card * s := by simp
    rw [hrest]
    have hcer := card_erase_add_one hcP_B
    have : (Bcls.erase cP).card * s + s = Bcls.card * s := by rw [← hcer]; ring
    rw [hBcls_card] at this
    omega
  have hhit : ∀ y ∈ B, ∃ w ∈ cls f cM, adj y w := by
    intro y hy
    by_contra hnone
    push Not at hnone
    have hacc_y : Accessible adj f cM (f y) :=
      accessible_step accessible_self ⟨y, mem_filter.mpr ⟨mem_univ y, rfl⟩, hnone⟩
    exact (mem_sdiff.mp (mem_filter.mp hy).2).2 (mem_filter.mpr ⟨mem_univ (f y), hacc_y⟩)
  let E : Finset (V × V) := (B ×ˢ cls f cM).filter fun p => adj p.1 p.2
  have hlb : B.card ≤ E.card := by
    have : E.card = ∑ y ∈ B, ((cls f cM).filter (adj y)).card := by
      simp only [E, card_eq_sum_ones, sum_filter, sum_product]
    rw [this]
    calc B.card = ∑ _y ∈ B, 1 := by simp
      _ ≤ ∑ y ∈ B, ((cls f cM).filter (adj y)).card := sum_le_sum fun y hy => by
          obtain ⟨w, hw, ha⟩ := hhit y hy
          exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, ha⟩⟩
  have hub : E.card ≤ (cls f cM).card * r := by
    have : E.card = ∑ z ∈ cls f cM, (B.filter (fun y => adj y z)).card := by
      simp only [E, card_eq_sum_ones, sum_filter, sum_product_right]
    rw [this]
    calc ∑ z ∈ cls f cM, (B.filter (fun y => adj y z)).card
        ≤ ∑ _z ∈ cls f cM, r := sum_le_sum fun z _ => by
          have hsub : B.filter (fun y => adj y z) ⊆ univ.filter (adj z) := fun y hy =>
            mem_filter.mpr ⟨mem_univ y, hsym y z (mem_filter.mp hy).2⟩
          exact (card_le_card hsub).trans (hdeg z)
      _ = (cls f cM).card * r := by simp
  nlinarith

/-- Reachability to `cM` in `H(G, f) - W`. -/
def AccessibleAvoid (adj : V → V → Prop) {k : ℕ} (f : V → Fin k) (cM W c : Fin k) : Prop :=
  ∃ l : List (Fin k),
    (cM :: l).Nodup ∧
    W ∉ cM :: l ∧
    (∀ i : ℕ, (hi : i < l.length) → HAdj adj f (l[i]) ((cM :: l)[i]'(by simp; omega))) ∧
    ((cM :: l)[l.length]'(by simp)) = c

/-- A class `W ∈ A` is terminal if every `U ∈ A \ {W}` reaches `cM` in `H(G, f) - W`. -/
def Terminal (adj : V → V → Prop) {k : ℕ} (f : V → Fin k) (cM W : Fin k) : Prop :=
  Accessible adj f cM W ∧
  ∀ U : Fin k, Accessible adj f cM U → U ≠ W → AccessibleAvoid adj f cM W U

omit [DecidableEq V] in
/-- Every accessible class set `A` contains a terminal class (maximum shortest-path distance). -/
theorem exists_terminal {adj : V → V → Prop} {k : ℕ} {f : V → Fin k} {cM : Fin k} :
    ∃ W : Fin k, Terminal adj f cM W := by
  let A : Finset (Fin k) := univ.filter (Accessible adj f cM)
  have hAne : A.Nonempty := ⟨cM, mem_filter.mpr ⟨mem_univ cM, accessible_self⟩⟩
  let hasLen (c : Fin k) (n : ℕ) : Prop :=
    ∃ l : List (Fin k), l.length = n ∧ (cM :: l).Nodup ∧
      (∀ i : ℕ, (hi : i < l.length) → HAdj adj f (l[i]) ((cM :: l)[i]'(by simp; omega))) ∧
      ((cM :: l)[l.length]'(by simp)) = c
  let dist (c : Fin k) : ℕ :=
    if h : ∃ n, hasLen c n then Nat.find h else 0
  have hdist_spec : ∀ c ∈ A, hasLen c (dist c) := by
    intro c hc
    obtain ⟨l, hnd, hst, hlast⟩ := (mem_filter.mp hc).2
    have hex : ∃ n, hasLen c n := ⟨l.length, l, rfl, hnd, hst, hlast⟩
    simp only [dist, dif_pos hex]
    exact Nat.find_spec hex
  have hdist_min : ∀ c ∈ A, ∀ n, hasLen c n → dist c ≤ n := by
    intro c _ n hn
    have hex : ∃ m, hasLen c m := ⟨n, hn⟩
    simp only [dist, dif_pos hex]
    exact Nat.find_min' hex hn
  obtain ⟨W, hWA, hWmax⟩ := exists_max_image A dist hAne
  refine ⟨W, (mem_filter.mp hWA).2, fun U hUA hneW => ?_⟩
  have hUmem : U ∈ A := mem_filter.mpr ⟨mem_univ U, hUA⟩
  obtain ⟨l, hlen, hnd, hst, hlast⟩ := hdist_spec U hUmem
  refine ⟨l, hnd, ?_, hst, hlast⟩
  intro hWmem
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hWmem
  have hidx_le : idx ≤ l.length := by simp at hidx_lt; omega
  have hidx_lt_len : idx < l.length := by
    by_contra hge
    have heq_len : idx = l.length := by omega
    subst heq_len
    exact hneW (hlast.symm.trans hidx_eq)
  let l' := l.take idx
  have hl'_len : l'.length = idx := by simp [l', List.length_take, Nat.min_eq_left hidx_le]
  have hW_has : hasLen W idx := by
    refine ⟨l', hl'_len, (List.Sublist.cons_cons cM (List.take_sublist idx l)).nodup hnd, ?_, ?_⟩
    · intro i hi
      have hi_l : i < l.length := by simp [hl'_len] at hi; omega
      have hs := hst i hi_l
      have h1 : l'[i] = l[i] := by simp [l', List.getElem_take]
      have h2 : (cM :: l')[i]'(by simp; omega) = (cM :: l)[i]'(by simp; omega) := by
        cases i with
        | zero => simp
        | succ j => simp [l', List.getElem_take]
      simpa [h1, h2] using hs
    · cases idx with
      | zero => simpa [l', hl'_len] using hidx_eq
      | succ j =>
        simp only [hl'_len, List.getElem_cons_succ, l', List.getElem_take]
        simpa [List.getElem_cons_succ] using hidx_eq
  have hdW := hdist_min W hWA idx hW_has
  have hmaxU := hWmax U hUmem
  omega

/-- General path-shift preserving the exact cardinality of every class outside the path,
incrementing `cM` by 1, and decrementing the endpoint `U` by 1. -/
lemma shift_path_general {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    {k : ℕ} :
    ∀ (l : List (Fin k)) (cM : Fin k) (f : V → Fin k),
      Proper adj f →
      (cM :: l).Nodup →
      l ≠ [] →
      (∀ i : ℕ, (hi : i < l.length) → HAdj adj f (l[i]) ((cM :: l)[i]'(by simp; omega))) →
      ∃ f' : V → Fin k, Proper adj f' ∧
        (cls f' cM).card = (cls f cM).card + 1 ∧
        (cls f' ((cM :: l)[l.length]'(by simp))).card + 1 =
          (cls f ((cM :: l)[l.length]'(by simp))).card ∧
        (∀ c : Fin k, c ≠ cM → c ≠ ((cM :: l)[l.length]'(by simp)) →
          (cls f' c).card = (cls f c).card) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ hne; exact (hne rfl).elim
  | cons c1 rest ih =>
    intro cM f hprop hnd _ hstep
    have hstep0 := hstep 0 (by simp)
    simp only [List.getElem_cons_zero] at hstep0
    obtain ⟨v, hv, hvfree⟩ := hstep0
    have hfv : f v = c1 := (mem_filter.mp hv).2
    have hnd_cons := List.nodup_cons.mp hnd
    have hcM_ne_c1 : cM ≠ c1 := fun h => hnd_cons.1 (by simp [h])
    let f1 : V → Fin k := Function.update f v cM
    have hf1_prop : Proper adj f1 := proper_update hsym hirr hprop hvfree
    have hother_eq : ∀ d : Fin k, d ≠ cM → d ≠ c1 → cls f1 d = cls f d := fun d h1 h2 =>
      cls_update_other f v h1 (by rw [hfv]; exact h2)
    have hcM_sz : (cls f1 cM).card = (cls f cM).card + 1 := by
      have hv_nmem : v ∉ cls f cM := by
        simp only [cls, mem_filter, mem_univ, true_and]; rw [hfv]; exact hcM_ne_c1.symm
      rw [show cls f1 cM = insert v (cls f cM) from cls_update_eq f v cM,
        card_insert_of_notMem hv_nmem]
    have hc1_er : cls f1 c1 = (cls f c1).erase v := by
      simpa [f1, hfv] using cls_update_old f v (by rw [hfv]; exact hcM_ne_c1)
    have hc1_sz : (cls f1 c1).card + 1 = (cls f c1).card := by
      rw [hc1_er, card_erase_add_one hv]
    cases rest with
    | nil =>
      refine ⟨f1, hf1_prop, hcM_sz, ?_, ?_⟩
      · simpa using hc1_sz
      · intro c hc1 hc2
        rw [hother_eq c hc1 (by simpa using hc2)]
    | cons c2 rest2 =>
      have hlast_eq : (c1 :: c2 :: rest2)[(c2 :: rest2).length]'(by simp) =
          (cM :: c1 :: c2 :: rest2)[(c1 :: c2 :: rest2).length]'(by simp) := by simp
      have hstep_tail : ∀ i : ℕ, (hi : i < (c2 :: rest2).length) →
          HAdj adj f1 ((c2 :: rest2)[i]) ((c1 :: c2 :: rest2)[i]'(Nat.lt_trans hi (by simp))) := by
        intro i hi
        have hs := hstep (i + 1) (by simpa using hi)
        simp only [List.getElem_cons_succ] at hs
        obtain ⟨w, hw, hwfree⟩ := hs
        have hri_neM : (c2 :: rest2)[i] ≠ cM := fun h =>
          hnd_cons.1 (h ▸ List.mem_cons_of_mem c1 (List.getElem_mem hi))
        have hri_ne1 : (c2 :: rest2)[i] ≠ c1 := fun h =>
          (List.nodup_cons.mp hnd_cons.2).1 (h ▸ List.getElem_mem hi)
        refine ⟨w, by rwa [hother_eq _ hri_neM hri_ne1], ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hwfree ⊢
          intro z hz; rw [hc1_er] at hz; exact hwfree z (mem_of_mem_erase hz)
        | succ j =>
          simp only [List.getElem_cons_succ] at hwfree ⊢
          have hj : j < (c2 :: rest2).length := by simp at hi ⊢; omega
          have hrj_neM : (c2 :: rest2)[j] ≠ cM := fun h =>
            hnd_cons.1 (h ▸ List.mem_cons_of_mem c1 (List.getElem_mem hj))
          have hrj_ne1 : (c2 :: rest2)[j] ≠ c1 := fun h =>
            (List.nodup_cons.mp hnd_cons.2).1 (h ▸ List.getElem_mem hj)
          intro z hz; rw [hother_eq _ hrj_neM hrj_ne1] at hz; exact hwfree z hz
      obtain ⟨f', hf'p, hf'c1, hf'last, hf'mid⟩ :=
        ih c1 f1 hf1_prop hnd_cons.2 (List.cons_ne_nil c2 rest2) hstep_tail
      have hlast_mem : (c2 :: rest2)[rest2.length]'(by simp) ∈ c2 :: rest2 :=
        List.getElem_mem (by simp)
      have hlast_ne_M : (cM :: c1 :: c2 :: rest2)[(c1 :: c2 :: rest2).length]'(by simp) ≠ cM := by
        intro h
        exact hnd_cons.1 (h ▸ List.mem_cons_of_mem c1 hlast_mem)
      have hlast_ne_1 : (cM :: c1 :: c2 :: rest2)[(c1 :: c2 :: rest2).length]'(by simp) ≠ c1 := by
        intro h
        exact (List.nodup_cons.mp hnd_cons.2).1 (h ▸ hlast_mem)
      refine ⟨f', hf'p, ?_, ?_, ?_⟩
      · have := hf'mid cM hcM_ne_c1 (by rw [hlast_eq]; exact hlast_ne_M.symm)
        rw [this, hcM_sz]
      · rw [hlast_eq] at hf'last
        rw [hother_eq _ hlast_ne_M hlast_ne_1] at hf'last
        exact hf'last
      · intro c hcM hcl
        by_cases hc1 : c = c1
        · subst hc1; omega
        · have := hf'mid c hc1 (by rwa [hlast_eq])
          rw [this, hother_eq c hcM hc1]

/-- **First Transformation switch step (Kierstead-Kostochka 2008):**
Given a proper coloring `f` with `|cls f cM| + 1 = s`, `|cls f W| = s`, `|cls f U| = s`,
a `Nodup` path from `cM` to `U` avoiding both `W` and `Y`, `z ∈ cls f W` movable to `U`,
and `y ∈ cls f Y` (`Y ≠ W`, `Y ≠ cM`) whose unique neighbor in `cls f W` is `z`:
there is a proper coloring `f'` of `G` with `|cls f' cM| = s`, `|cls f' Y| = |cls f Y| - 1`,
and every other class keeping its exact cardinality.
(If `Y = cP`, this immediately yields an exact equitable coloring!) -/
theorem first_transformation_switch {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    {k s : ℕ} {f : V → Fin k} {cM W U Y : Fin k} {z y : V}
    (hprop : Proper adj f)
    (hM : (cls f cM).card + 1 = s)
    (hW_sz : (cls f W).card = s)
    (hU_sz : (cls f U).card = s)
    (hU_ne_cM : U ≠ cM)
    (l : List (Fin k))
    (hnd : (cM :: l).Nodup)
    (hW_nmem : W ∉ cM :: l)
    (hY_nmem : Y ∉ cM :: l)
    (hstep : ∀ i : ℕ, (hi : i < l.length) → HAdj adj f (l[i]) ((cM :: l)[i]'(by simp; omega)))
    (hlast : ((cM :: l)[l.length]'(by simp)) = U)
    (hzW : z ∈ cls f W)
    (hzmov : Movable adj f z U)
    (hyY : y ∈ cls f Y)
    (hY_ne_W : Y ≠ W)
    (huniq : (cls f W).filter (adj y) = {z}) :
    ∃ f' : V → Fin k, Proper adj f' ∧
      (cls f' cM).card = s ∧
      (cls f' Y).card + 1 = (cls f Y).card ∧
      (∀ c : Fin k, c ≠ cM → c ≠ Y → (cls f' c).card = (cls f c).card) := by
  have hfz : f z = W := (mem_filter.mp hzW).2
  have hfy : f y = Y := (mem_filter.mp hyY).2
  have hU_mem : U ∈ cM :: l := by rw [← hlast]; exact List.getElem_mem (by simp)
  have hU_ne_W : U ≠ W := fun h => hW_nmem (h ▸ hU_mem)
  have hU_ne_Y : U ≠ Y := fun h => hY_nmem (h ▸ hU_mem)
  have hY_ne_cM : Y ≠ cM := fun h => hY_nmem (by simp [h])
  have hl_ne : l ≠ [] := by
    intro hnil; subst hnil; simp at hlast; exact hU_ne_cM hlast.symm
  have hy_ne_z : y ≠ z := fun h => hY_ne_W (by rw [← hfy, h, hfz])
  let f1 : V → Fin k := Function.update (Function.update f z U) y W
  have hfree_y_W' : ∀ w ∈ cls (Function.update f z U) W, ¬ adj y w := by
    intro w hw hadj
    have hcl : cls (Function.update f z U) W = (cls f W).erase z := by
      have := cls_update_old f z (by rw [hfz]; exact hU_ne_W)
      rwa [hfz] at this
    rw [hcl] at hw
    have hw_filt : w ∈ (cls f W).filter (adj y) := mem_filter.mpr ⟨mem_of_mem_erase hw, hadj⟩
    rw [huniq, mem_singleton] at hw_filt
    exact (mem_erase.mp hw).1 hw_filt
  have hf1_prop : Proper adj f1 :=
    proper_update hsym hirr (proper_update hsym hirr hprop hzmov) hfree_y_W'
  have hW_sz1 : (cls f1 W).card = (cls f W).card := by
    have hz_old : cls (Function.update f z U) W = (cls f W).erase z := by
      simpa [hfz] using cls_update_old f z (by rw [hfz]; exact hU_ne_W)
    have hy_nmem_W : y ∉ (cls f W).erase z := fun hm =>
      hY_ne_W (by rw [← hfy]; exact (mem_filter.mp (mem_of_mem_erase hm)).2)
    rw [show cls f1 W = insert y (cls (Function.update f z U) W) from
        cls_update_eq (Function.update f z U) y W,
      hz_old, card_insert_of_notMem hy_nmem_W, card_erase_add_one hzW]
  have hfy1 : Function.update f z U y = Y := by rw [Function.update_of_ne hy_ne_z, hfy]
  have hU_sz1 : (cls f1 U).card = s + 1 := by
    have hz_nmem : z ∉ cls f U := by
      simp only [cls, mem_filter, mem_univ, true_and]; rw [hfz]; exact hU_ne_W.symm
    rw [show cls f1 U = cls (Function.update f z U) U from
        cls_update_other _ y hU_ne_W (by rw [hfy1]; exact hU_ne_Y),
      show cls (Function.update f z U) U = insert z (cls f U) from cls_update_eq f z U,
      card_insert_of_notMem hz_nmem, hU_sz]
  have hY_sz1 : (cls f1 Y).card + 1 = (cls f Y).card := by
    have h2 : cls f1 Y = (cls (Function.update f z U) Y).erase y := by
      simpa [f1, hfy1] using cls_update_old (Function.update f z U) y (by rw [hfy1]; exact hY_ne_W.symm)
    have h1 : cls (Function.update f z U) Y = cls f Y :=
      cls_update_other f z hU_ne_Y.symm (by rw [hfz]; exact hY_ne_W)
    rw [h2, h1, card_erase_add_one hyY]
  have hother1 : ∀ c : Fin k, c ≠ W → c ≠ U → c ≠ Y → cls f1 c = cls f c := fun c h1 h2 h3 => by
    rw [show f1 = Function.update (Function.update f z U) y W from rfl,
      cls_update_other _ y h1 (by rw [hfy1]; exact h3),
      cls_update_other f z h2 (by rw [hfz]; exact h1)]
  have hstep1 : ∀ i : ℕ, (hi : i < l.length) →
      HAdj adj f1 (l[i]) ((cM :: l)[i]'(by simp; omega)) := by
    intro i hi
    obtain ⟨w, hw, hwfree⟩ := hstep i hi
    have hsrc_ne_W : l[i] ≠ W := fun h => hW_nmem (h ▸ List.mem_cons_of_mem cM (List.getElem_mem hi))
    have hsrc_ne_Y : l[i] ≠ Y := fun h => hY_nmem (h ▸ List.mem_cons_of_mem cM (List.getElem_mem hi))
    have hsrc_mem : w ∈ cls f1 (l[i]) := by
      by_cases hUeq : l[i] = U
      · rw [hUeq] at hw ⊢
        have h1 : cls f1 U = cls (Function.update f z U) U :=
          cls_update_other _ y hU_ne_W (by rw [hfy1]; exact hU_ne_Y)
        rw [h1, cls_update_eq]
        exact mem_insert_of_mem hw
      · rwa [hother1 _ hsrc_ne_W hUeq hsrc_ne_Y]
    have htgt_ne_W : (cM :: l)[i]'(by simp; omega) ≠ W := fun h =>
      hW_nmem (h ▸ List.getElem_mem (by simp; omega))
    have htgt_ne_Y : (cM :: l)[i]'(by simp; omega) ≠ Y := fun h =>
      hY_nmem (h ▸ List.getElem_mem (by simp; omega))
    have htgt_ne_U : (cM :: l)[i]'(by simp; omega) ≠ U := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hlast.symm)
      omega
    refine ⟨w, hsrc_mem, ?_⟩
    intro q hq; rw [hother1 _ htgt_ne_W htgt_ne_U htgt_ne_Y] at hq; exact hwfree q hq
  obtain ⟨f', hf'p, hf'M, hf'U, hf'mid⟩ := shift_path_general hsym hirr l cM f1 hf1_prop hnd hl_ne hstep1
  rw [hlast] at hf'U hf'mid
  have hcM_eq1 : (cls f1 cM).card = (cls f cM).card := by
    have hW_ne_cM : cM ≠ W := fun h => hW_nmem (by simp [h])
    rw [hother1 cM hW_ne_cM hU_ne_cM.symm hY_ne_cM.symm]
  refine ⟨f', hf'p, by omega, ?_, ?_⟩
  · have := hf'mid Y hY_ne_cM hU_ne_Y.symm
    omega
  · intro c hcM hcY
    by_cases hcU : c = U
    · subst hcU; omega
    · by_cases hcW : c = W
      · subst hcW; rw [hf'mid c hcM hcU, hW_sz1]
      · rw [hf'mid c hcM hcU, hother1 c hcW hcU hcY]

end E19KK2008

namespace E19KK2008

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- For a nearly equitable coloring with `cP ∉ A`, there exists a terminal class `W ∈ A` with
`W ≠ cM` (hence `(cls f W).card = s`). -/
theorem exists_terminal_ne {adj : V → V → Prop} {k : ℕ} {f : V → Fin k} {cM : Fin k}
    (hge2 : 2 ≤ (univ.filter (Accessible adj f cM)).card) :
    ∃ W : Fin k, Terminal adj f cM W ∧ W ≠ cM := by
  let A : Finset (Fin k) := univ.filter (Accessible adj f cM)
  have hAne : A.Nonempty := card_pos.mp (by change 2 ≤ A.card at hge2; omega)
  let hasLen (c : Fin k) (n : ℕ) : Prop :=
    ∃ l : List (Fin k), l.length = n ∧ (cM :: l).Nodup ∧
      (∀ i : ℕ, (hi : i < l.length) → HAdj adj f (l[i]) ((cM :: l)[i]'(by simp; omega))) ∧
      ((cM :: l)[l.length]'(by simp)) = c
  let dist (c : Fin k) : ℕ :=
    if h : ∃ n, hasLen c n then Nat.find h else 0
  have hdist_spec : ∀ c ∈ A, hasLen c (dist c) := by
    intro c hc
    obtain ⟨l, hnd, hst, hlast⟩ := (mem_filter.mp hc).2
    have hex : ∃ n, hasLen c n := ⟨l.length, l, rfl, hnd, hst, hlast⟩
    simp only [dist, dif_pos hex]
    exact Nat.find_spec hex
  have hdist_min : ∀ c ∈ A, ∀ n, hasLen c n → dist c ≤ n := by
    intro c _ n hn
    have hex : ∃ m, hasLen c m := ⟨n, hn⟩
    simp only [dist, dif_pos hex]
    exact Nat.find_min' hex hn
  obtain ⟨W, hWA, hWmax⟩ := exists_max_image A dist hAne
  have hW_ne : W ≠ cM := by
    intro hWcM
    have h0 : dist cM = 0 := by
      have := hdist_min cM (mem_filter.mpr ⟨mem_univ cM, accessible_self⟩) 0
        ⟨[], rfl, by simp, fun _ hi => by simp at hi, by simp⟩
      omega
    obtain ⟨U, hUA, hU_ne⟩ := exists_mem_ne hge2 cM
    obtain ⟨l, hlen, _, _, hlast⟩ := hdist_spec U hUA
    have hl_pos : 1 ≤ l.length := by
      cases l with
      | nil => simp at hlast; exact (hU_ne hlast.symm).elim
      | cons _ _ => simp
    have hle := hWmax U hUA
    rw [hWcM, h0] at hle
    -- dist U = 0 forces U = cM, contradiction
    have hU_has0 : hasLen U 0 := by
      have : dist U = 0 := by omega
      rw [← this]; exact hdist_spec U hUA
    obtain ⟨l0, hl0, _, _, hlast0⟩ := hU_has0
    cases l0 with
    | nil => simp at hlast0; exact hU_ne hlast0.symm
    | cons _ _ => simp at hl0
  refine ⟨W, ⟨(mem_filter.mp hWA).2, fun U hUA hneW => ?_⟩, hW_ne⟩
  have hUmem : U ∈ A := mem_filter.mpr ⟨mem_univ U, hUA⟩
  obtain ⟨l, hlen, hnd, hst, hlast⟩ := hdist_spec U hUmem
  refine ⟨l, hnd, ?_, hst, hlast⟩
  intro hWmem
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hWmem
  have hidx_le : idx ≤ l.length := by simp at hidx_lt; omega
  have hidx_lt_len : idx < l.length := by
    by_contra hge
    have heq_len : idx = l.length := by omega
    subst heq_len
    exact hneW (hlast.symm.trans hidx_eq)
  let l' := l.take idx
  have hl'_len : l'.length = idx := by simp [l', List.length_take, Nat.min_eq_left hidx_le]
  have hW_has : hasLen W idx := by
    refine ⟨l', hl'_len, (List.Sublist.cons_cons cM (List.take_sublist idx l)).nodup hnd, ?_, ?_⟩
    · intro i hi
      have hi_l : i < l.length := by simp [hl'_len] at hi; omega
      have hs := hst i hi_l
      have h1 : l'[i] = l[i] := by simp [l', List.getElem_take]
      have h2 : (cM :: l')[i]'(by simp; omega) = (cM :: l)[i]'(by simp; omega) := by
        cases i with
        | zero => simp
        | succ j => simp [l', List.getElem_take]
      simpa [h1, h2] using hs
    · cases idx with
      | zero => simpa [l', hl'_len] using hidx_eq
      | succ j =>
        simp only [hl'_len, List.getElem_cons_succ, l', List.getElem_take]
        simpa [List.getElem_cons_succ] using hidx_eq
  have hdW := hdist_min W hWA idx hW_has
  have hmaxU := hWmax U hUmem
  omega

/-- **First Transformation Gluing Lemma (Kierstead-Kostochka 2008):**
If `W` is terminal (`W ≠ cM`), `y ∈ B` has unique neighbor `z` in `cls f W`, `z` is movable to
`U ∈ A \ {W}`, AND `G[B \ {y}]` has an exact equitable `|Bcls|`-coloring (all classes size `s`),
then `G` has an exact equitable `(r + 1)`-coloring. -/
theorem first_transformation_glue {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    {r s : ℕ} {f : V → Fin (r + 1)} {cM cP W U : Fin (r + 1)} {z y : V}
    (hne : NearlyEq adj s f cM cP)
    (hno_acc : ¬ Accessible adj f cM cP)
    (hW_term : Terminal adj f cM W)
    (hW_ne_cM : W ≠ cM)
    (hU_A : Accessible adj f cM U)
    (hU_ne_W : U ≠ W)
    (hzW : z ∈ cls f W)
    (hzmov : Movable adj f z U)
    (hyB : ¬ Accessible adj f cM (f y))
    (huniq : (cls f W).filter (adj y) = {z})
    (hB_col :
      let B : Finset V := univ.filter fun v => ¬ Accessible adj f cM (f v)
      let Bcls : Finset (Fin (r + 1)) := univ.filter fun c => ¬ Accessible adj f cM c
      ∃ gB : (B.erase y) → Fin Bcls.card,
        (∀ a b : B.erase y, adj a.1 b.1 → gB a ≠ gB b) ∧
        (∀ c : Fin Bcls.card, (univ.filter fun a : B.erase y => gB a = c).card = s)) :
    ∃ f' : V → Fin (r + 1), EquitableExact adj s f' := by
  obtain ⟨hprop, hcne, hM, hP, hmid⟩ := hne
  let A : Finset (Fin (r + 1)) := univ.filter (Accessible adj f cM)
  let Bcls : Finset (Fin (r + 1)) := univ.filter fun c => ¬ Accessible adj f cM c
  let B : Finset V := univ.filter fun v => ¬ Accessible adj f cM (f v)
  let VA : Finset V := insert y (univ.filter fun v => Accessible adj f cM (f v))
  have hsum_AB : A.card + Bcls.card = r + 1 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (r + 1))))
      (p := Accessible adj f cM)
    simpa [A, Bcls] using this
  -- Build exact equitable coloring of G[VA] using A.card colors
  have hVA_col : ∃ gA : VA → Fin A.card,
      (∀ a b : VA, adj a.1 b.1 → gA a ≠ gA b) ∧
      (∀ c : Fin A.card, (univ.filter fun a : VA => gA a = c).card = s) := by
    let eA : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
    have hW_memA : W ∈ A := mem_filter.mpr ⟨mem_univ W, hW_term.1⟩
    have hcM_memA : cM ∈ A := mem_filter.mpr ⟨mem_univ cM, accessible_self⟩
    have hU_memA : U ∈ A := mem_filter.mpr ⟨mem_univ U, hU_A⟩
    let g0 : VA → Fin A.card := fun a =>
      if ha : a.1 = y then eA ⟨W, hW_memA⟩
      else eA ⟨f a.1, by
        have hm := mem_insert.mp a.2
        rcases hm with h | h
        · exact (ha h).elim
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩⟩
    have hcls_g0 : ∀ c : A,
        (cls g0 (eA c)).card =
          if c.1 = W then s + 1
          else if c.1 = cM then s - 1
          else s := by
      intro c
      have hcard_base : (cls f c.1).card = if c.1 = cM then s - 1 else s := by
        by_cases h1 : c.1 = cM
        · rw [if_pos h1, h1]; omega
        · rw [if_neg h1]
          have hneP : c.1 ≠ cP := fun h => hno_acc (h ▸ (mem_filter.mp c.2).2)
          exact hmid c.1 h1 hneP
      by_cases hcW : c.1 = W
      · rw [if_pos hcW]
        have hbij : (cls g0 (eA c)).card = (insert y (cls f W)).card := by
          refine card_bij (fun a _ => a.1) ?_ ?_ ?_
          · intro a ha
            have hga : g0 a = eA c := (mem_filter.mp ha).2
            by_cases hay : a.1 = y
            · rw [hay]; exact mem_insert_self y _
            · simp only [g0, dif_neg hay] at hga
              have hfeq : f a.1 = c.1 := congrArg Subtype.val (eA.injective hga)
              exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ a.1, hfeq.trans hcW⟩)
          · intro a1 _ a2 _ h; exact Subtype.ext h
          · intro v hv
            rcases mem_insert.mp hv with hv_eq | hvW
            · subst hv_eq
              refine ⟨⟨v, mem_insert_self v _⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
              simp only [g0, dif_pos rfl]
              exact congrArg eA (Subtype.ext hcW.symm)
            · have hvW' : f v = W := (mem_filter.mp hvW).2
              have hv_in : v ∈ VA := mem_insert_of_mem (mem_filter.mpr ⟨mem_univ v, hvW'.symm ▸ hW_term.1⟩)
              have hvy : v ≠ y := fun h => hyB (by rw [← h, hvW']; exact hW_term.1)
              refine ⟨⟨v, hv_in⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
              simp only [g0, dif_neg hvy]
              exact congrArg eA (Subtype.ext (hvW'.trans hcW.symm))
        rw [hbij, card_insert_of_notMem (fun hm => hyB (by rw [(mem_filter.mp hm).2]; exact hW_term.1))]
        have := hmid W hW_ne_cM (fun h => hno_acc (h ▸ hW_term.1))
        omega
      · rw [if_neg hcW]
        have hbij : (cls g0 (eA c)).card = (cls f c.1).card := by
          refine card_bij (fun a _ => a.1) ?_ ?_ ?_
          · intro a ha
            have hga : g0 a = eA c := (mem_filter.mp ha).2
            by_cases hay : a.1 = y
            · simp only [g0, dif_pos hay] at hga
              exact (hcW (congrArg Subtype.val (eA.injective hga)).symm).elim
            · simp only [g0, dif_neg hay] at hga
              exact mem_filter.mpr ⟨mem_univ a.1, congrArg Subtype.val (eA.injective hga)⟩
          · intro a1 _ a2 _ h; exact Subtype.ext h
          · intro v hv
            have hfv : f v = c.1 := (mem_filter.mp hv).2
            have hv_in : v ∈ VA := mem_insert_of_mem (mem_filter.mpr ⟨mem_univ v, hfv.symm ▸ (mem_filter.mp c.2).2⟩)
            have hvy : v ≠ y := fun h => hyB (by rw [← h, hfv]; exact (mem_filter.mp c.2).2)
            refine ⟨⟨v, hv_in⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
            simp only [g0, dif_neg hvy]
            exact congrArg eA (Subtype.ext hfv)
        rw [hbij, hcard_base]
    -- Move z (in VA, color W) to U, then shift along path from cM to U in H - W!
    let adjA : VA → VA → Prop := fun a b => adj a.1 b.1
    have hsymA : ∀ a b : VA, adjA a b → adjA b a := fun _ _ h => hsym _ _ h
    have hirrA : ∀ a : VA, ¬ adjA a a := fun _ h => hirr _ h
    have hz_in : z ∈ VA := mem_insert_of_mem (mem_filter.mpr ⟨mem_univ z, by rw [(mem_filter.mp hzW).2]; exact hW_term.1⟩)
    let zA : VA := ⟨z, hz_in⟩
    let yA : VA := ⟨y, mem_insert_self y _⟩
    have hzy : z ≠ y := fun h => hyB (by rw [← h, (mem_filter.mp hzW).2]; exact hW_term.1)
    let g1 : VA → Fin A.card := Function.update g0 zA (eA ⟨U, hU_memA⟩)
    have hg1_prop : Proper adjA g1 := by
      intro a b hab heq
      by_cases ha : a = zA
      · rw [ha] at hab heq
        by_cases hb : b = zA
        · rw [hb] at hab; exact hirr z hab
        · dsimp only [g1] at heq
          rw [Function.update_self, Function.update_of_ne hb] at heq
          by_cases hby : b.1 = y
          · simp only [g0, dif_pos hby] at heq
            exact hU_ne_W (congrArg Subtype.val (eA.injective heq))
          · simp only [g0, dif_neg hby] at heq
            have hfbe : f b.1 = U := congrArg Subtype.val (eA.injective heq.symm)
            exact hzmov b.1 (mem_filter.mpr ⟨mem_univ b.1, hfbe⟩) hab
      · by_cases hb : b = zA
        · rw [hb] at hab heq
          dsimp only [g1] at heq
          rw [Function.update_self, Function.update_of_ne ha] at heq
          by_cases hay : a.1 = y
          · simp only [g0, dif_pos hay] at heq
            exact hU_ne_W (congrArg Subtype.val (eA.injective heq.symm))
          · simp only [g0, dif_neg hay] at heq
            have hfae : f a.1 = U := congrArg Subtype.val (eA.injective heq)
            exact hzmov a.1 (mem_filter.mpr ⟨mem_univ a.1, hfae⟩) (hsym a.1 z hab)
        · dsimp only [g1] at heq
          rw [Function.update_of_ne ha, Function.update_of_ne hb] at heq
          by_cases hay : a.1 = y
          · by_cases hby : b.1 = y
            · dsimp only [adjA] at hab
              exact hirr y (by simpa [hay, hby] using hab)
            · simp only [g0, dif_pos hay, dif_neg hby] at heq
              have hfbW : f b.1 = W := congrArg Subtype.val (eA.injective heq.symm)
              have hb_filt : b.1 ∈ (cls f W).filter (adj y) :=
                mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ b.1, hfbW⟩, by dsimp only [adjA] at hab; simpa [hay] using hab⟩
              rw [huniq, mem_singleton] at hb_filt
              exact hb (Subtype.ext hb_filt)
          · by_cases hby : b.1 = y
            · simp only [g0, dif_neg hay, dif_pos hby] at heq
              have hfaW : f a.1 = W := congrArg Subtype.val (eA.injective heq)
              have ha_filt : a.1 ∈ (cls f W).filter (adj y) :=
                mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ a.1, hfaW⟩, hsym a.1 y (by dsimp only [adjA] at hab; simpa [hby] using hab)⟩
              rw [huniq, mem_singleton] at ha_filt
              exact ha (Subtype.ext ha_filt)
            · simp only [g0, dif_neg hay, dif_neg hby] at heq
              exact hprop a.1 b.1 hab (congrArg Subtype.val (eA.injective heq))
    have hgz0 : g0 zA = eA ⟨W, hW_memA⟩ := by
      simp [g0, zA, hzy, (mem_filter.mp hzW).2]
    have hW_g1 : (cls g1 (eA ⟨W, hW_memA⟩)).card = s := by
      have hne_UW : eA ⟨U, hU_memA⟩ ≠ eA ⟨W, hW_memA⟩ := fun h =>
        hU_ne_W (congrArg Subtype.val (eA.injective h))
      have hz_mem0 : zA ∈ cls g0 (eA ⟨W, hW_memA⟩) := mem_filter.mpr ⟨mem_univ _, hgz0⟩
      rw [show cls g1 (eA ⟨W, hW_memA⟩) = (cls g0 (eA ⟨W, hW_memA⟩)).erase zA from by
          simpa [g1, hgz0] using cls_update_old g0 zA (by rw [hgz0]; exact hne_UW)]
      have h1 := card_erase_add_one hz_mem0
      have h2 := hcls_g0 ⟨W, hW_memA⟩
      simp at h2
      omega
    have hU_g1 : (cls g1 (eA ⟨U, hU_memA⟩)).card = if U = cM then s else s + 1 := by
      have hne_UW : eA ⟨U, hU_memA⟩ ≠ eA ⟨W, hW_memA⟩ := fun h =>
        hU_ne_W (congrArg Subtype.val (eA.injective h))
      have hz_nmem : zA ∉ cls g0 (eA ⟨U, hU_memA⟩) := by
        simp only [cls, mem_filter, mem_univ, true_and, hgz0]; exact hne_UW.symm
      rw [show cls g1 (eA ⟨U, hU_memA⟩) = insert zA (cls g0 (eA ⟨U, hU_memA⟩)) from
          cls_update_eq g0 zA _,
        card_insert_of_notMem hz_nmem]
      have := hcls_g0 ⟨U, hU_memA⟩
      rw [if_neg hU_ne_W] at this
      by_cases hUcM : U = cM
      · rw [if_pos hUcM] at this ⊢; omega
      · rw [if_neg hUcM] at this ⊢; omega
    have hother_g1 : ∀ c : A, c.1 ≠ W → c.1 ≠ U → (cls g1 (eA c)).card = if c.1 = cM then s - 1 else s := by
      intro c hcW hcU
      have h1 : eA c ≠ eA ⟨U, hU_memA⟩ := fun h => hcU (congrArg Subtype.val (eA.injective h))
      have h2 : eA c ≠ g0 zA := by rw [hgz0]; exact fun h => hcW (congrArg Subtype.val (eA.injective h))
      rw [cls_update_other g0 zA h1 h2]
      have := hcls_g0 c; rwa [if_neg hcW] at this
    by_cases hUcM : U = cM
    · refine ⟨g1, hg1_prop, fun d => ?_⟩
      let c := eA.symm d
      have hd : d = eA c := (eA.apply_symm_apply d).symm
      rw [hd]
      by_cases hcW : c.1 = W
      · have : c = ⟨W, hW_memA⟩ := Subtype.ext hcW
        rw [this]; exact hW_g1
      · by_cases hcU : c.1 = U
        · have : c = ⟨U, hU_memA⟩ := Subtype.ext hcU
          rw [this]
          change (cls g1 (eA ⟨U, hU_memA⟩)).card = s
          rw [hU_g1, if_pos hUcM]
        · have := hother_g1 c hcW hcU
          rw [if_neg (by rwa [← hUcM])] at this
          exact this
    · obtain ⟨l, hnd, hW_nmem, hstep, hlast⟩ := hW_term.2 U hU_A hU_ne_W
      have hmemA_l : ∀ c ∈ cM :: l, c ∈ A := by
        intro c hc
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hc
        have hreach : ∀ j : ℕ, (hj : j ≤ l.length) → Accessible adj f cM ((cM :: l)[j]'(by simp; omega)) := by
          intro j
          induction j with
          | zero => intro _; simpa using accessible_self
          | succ j ih =>
            intro hj
            have hstep_j := hstep j (by omega)
            have hprev := ih (by omega)
            exact accessible_step hprev (by simpa [List.getElem_cons_succ] using hstep_j)
        have hidx_le : idx ≤ l.length := by simp at hidx_lt; omega
        exact mem_filter.mpr ⟨mem_univ _, hidx_eq ▸ hreach idx hidx_le⟩
      let lA : List (Fin A.card) := l.attach.map fun x => eA ⟨x.1, hmemA_l x.1 (List.mem_cons_of_mem cM x.2)⟩
      let cMA : Fin A.card := eA ⟨cM, hcM_memA⟩
      let UA : Fin A.card := eA ⟨U, hU_memA⟩
      have hlA_len : lA.length = l.length := by simp [lA]
      have hlA_ne : lA ≠ [] := by
        intro hnil
        have : l.length = 0 := by rw [← hlA_len, hnil]; rfl
        have : l = [] := List.eq_nil_of_length_eq_zero this
        subst this; simp at hlast; exact hUcM hlast.symm
      have hmap_eq : cMA :: lA = (cM :: l).attach.map
          (fun x => eA ⟨x.1, hmemA_l x.1 x.2⟩) := by
        simp [cMA, lA, List.attach_cons, List.map_cons]
      have hndA : (cMA :: lA).Nodup := by
        rw [hmap_eq]
        exact (List.nodup_attach.mpr hnd).map fun _ _ heq =>
          Subtype.ext (Subtype.mk.inj (eA.injective heq))
      have hlastA : (cMA :: lA)[lA.length]'(by simp) = UA := by
        have hval : ((cMA :: lA)[lA.length]'(by simp)) =
            eA ⟨(cM :: l)[l.length]'(by simp), hmemA_l _ (List.getElem_mem (by simp))⟩ := by
          have h1 : (cMA :: lA)[lA.length]'(by simp) =
              ((cM :: l).attach.map (fun x => eA ⟨x.1, hmemA_l x.1 x.2⟩))[l.length]'(by simp) := by
            simp only [hmap_eq, hlA_len]
          rw [h1, List.getElem_map, List.getElem_attach]
        rw [hval]
        exact congrArg eA (Subtype.ext hlast)
      have hstepA : ∀ i : ℕ, (hi : i < lA.length) →
          HAdj adjA g1 (lA[i]) ((cMA :: lA)[i]'(by simp; omega)) := by
        intro i hi
        have hi_l : i < l.length := by rwa [← hlA_len]
        obtain ⟨w, hw, hwfree⟩ := hstep i hi_l
        have hwA : Accessible adj f cM (f w) := by
          rw [(mem_filter.mp hw).2]
          exact (mem_filter.mp (hmemA_l _ (List.mem_cons_of_mem cM (List.getElem_mem hi_l)))).2
        have hw_in : w ∈ VA := mem_insert_of_mem (mem_filter.mpr ⟨mem_univ w, hwA⟩)
        have hwy : w ≠ y := fun h => hyB (h ▸ hwA)
        have hsrc_ne_W : l[i] ≠ W := fun h => hW_nmem (h ▸ List.mem_cons_of_mem cM (List.getElem_mem hi_l))
        have htgt_ne_W : (cM :: l)[i]'(by simp; omega) ≠ W := fun h =>
          hW_nmem (h ▸ List.getElem_mem (by simp; omega))
        have htgt_ne_U : (cM :: l)[i]'(by simp; omega) ≠ U := by
          intro heq
          have := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hlast.symm)
          omega
        have hsrc_eq : lA[i] = eA ⟨l[i], hmemA_l _ (List.mem_cons_of_mem cM (List.getElem_mem hi_l))⟩ := by
          simp [lA]
        have htgt_eq : (cMA :: lA)[i]'(by simp; omega) =
            eA ⟨(cM :: l)[i]'(by simp; omega), hmemA_l _ (List.getElem_mem (by simp; omega))⟩ := by
          cases i with
          | zero => simp [cMA]
          | succ j => simp [lA]
        refine ⟨⟨w, hw_in⟩, ?_, ?_⟩
        · rw [cls, mem_filter]
          refine ⟨mem_univ _, ?_⟩
          rw [hsrc_eq]
          have hgw : g0 ⟨w, hw_in⟩ = eA ⟨l[i], hmemA_l _ (List.mem_cons_of_mem cM (List.getElem_mem hi_l))⟩ := by
            simp only [g0, dif_neg hwy]
            exact congrArg eA (Subtype.ext (mem_filter.mp hw).2)
          by_cases hwz : (⟨w, hw_in⟩ : VA) = zA
          · have : l[i] = W := by
              have hfw := (mem_filter.mp hw).2
              rw [show w = z from congrArg Subtype.val hwz, (mem_filter.mp hzW).2] at hfw
              exact hfw.symm
            exact (hsrc_ne_W this).elim
          · dsimp only [g1]; rw [Function.update_of_ne hwz, hgw]
        · intro q hq
          have hgq : g1 q = (cMA :: lA)[i]'(by simp; omega) := (mem_filter.mp hq).2
          rw [htgt_eq] at hgq
          have hqz : q ≠ zA := by
            intro heq; rw [heq] at hgq
            dsimp only [g1] at hgq; rw [Function.update_self] at hgq
            exact htgt_ne_U (congrArg Subtype.val (eA.injective hgq)).symm
          dsimp only [g1] at hgq; rw [Function.update_of_ne hqz] at hgq
          have hqy : q.1 ≠ y := by
            intro heq; simp only [g0, dif_pos heq] at hgq
            exact htgt_ne_W (congrArg Subtype.val (eA.injective hgq)).symm
          simp only [g0, dif_neg hqy] at hgq
          have hfq : f q.1 = (cM :: l)[i]'(by simp; omega) := congrArg Subtype.val (eA.injective hgq)
          exact hwfree q.1 (mem_filter.mpr ⟨mem_univ q.1, hfq⟩)
      obtain ⟨gA, hgAp, hgAM, hgAU, hgAmid⟩ :=
        shift_path_general hsymA hirrA lA cMA g1 hg1_prop hndA hlA_ne hstepA
      rw [hlastA] at hgAU hgAmid
      refine ⟨gA, hgAp, fun d => ?_⟩
      let c := eA.symm d
      have hd : d = eA c := (eA.apply_symm_apply d).symm
      rw [hd]
      by_cases hccM : c.1 = cM
      · have : c = ⟨cM, hcM_memA⟩ := Subtype.ext hccM
        rw [this]
        change (cls gA cMA).card = s
        rw [hgAM]
        have := hother_g1 ⟨cM, hcM_memA⟩ hW_ne_cM.symm (Ne.symm hUcM)
        simp only [if_true] at this
        have : (cls g1 cMA).card = s - 1 := this
        have hM' := hM
        omega
      · by_cases hcU : c.1 = U
        · have : c = ⟨U, hU_memA⟩ := Subtype.ext hcU
          rw [this]
          change (cls gA UA).card = s
          have hUg := hU_g1; rw [if_neg hUcM] at hUg
          have : (cls g1 UA).card = s + 1 := hUg
          omega
        · have hne_cMA : eA c ≠ cMA := fun h => hccM (congrArg Subtype.val (eA.injective h))
          have hne_UA : eA c ≠ UA := fun h => hcU (congrArg Subtype.val (eA.injective h))
          change (cls gA (eA c)).card = s
          rw [hgAmid (eA c) hne_cMA hne_UA]
          by_cases hcW : c.1 = W
          · have : c = ⟨W, hW_memA⟩ := Subtype.ext hcW
            rw [this]; exact hW_g1
          · have := hother_g1 c hcW hcU
            rwa [if_neg hccM] at this
  -- Glue gA (on VA, A.card colors) and gB (on B.erase y, Bcls.card colors)
  obtain ⟨gA, hgAp, hgAsz⟩ := hVA_col
  obtain ⟨gB, hgBp, hgBsz⟩ := hB_col
  let eSum : Fin A.card ⊕ Fin Bcls.card ≃ Fin (r + 1) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, hsum_AB])
  have hmem_choice : ∀ v : V, v ∈ VA ∨ v ∈ B.erase y := by
    intro v
    by_cases hvy : v = y
    · left; rw [hvy]; exact mem_insert_self y _
    · by_cases hvA : Accessible adj f cM (f v)
      · left; exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ v, hvA⟩)
      · right; exact mem_erase.mpr ⟨hvy, mem_filter.mpr ⟨mem_univ v, hvA⟩⟩
  have hdisj_v : ∀ v : V, v ∈ VA → v ∉ B.erase y := by
    intro v hvA hvB
    have hvy : v ≠ y := (mem_erase.mp hvB).1
    have hvnot : ¬ Accessible adj f cM (f v) := (mem_filter.mp (mem_erase.mp hvB).2).2
    rcases mem_insert.mp hvA with h | h
    · exact hvy h
    · exact hvnot (mem_filter.mp h).2
  let f' : V → Fin (r + 1) := fun v =>
    if hv : v ∈ VA then eSum (Sum.inl (gA ⟨v, hv⟩))
    else eSum (Sum.inr (gB ⟨v, (hmem_choice v).resolve_left hv⟩))
  refine ⟨f', fun u v huv heq => ?_, fun c => ?_⟩
  · by_cases hu : u ∈ VA <;> by_cases hv : v ∈ VA
    · simp only [f', dif_pos hu, dif_pos hv] at heq
      have := eSum.injective heq
      exact hgAp ⟨u, hu⟩ ⟨v, hv⟩ huv (Sum.inl.inj this)
    · simp only [f', dif_pos hu, dif_neg hv] at heq
      cases eSum.injective heq
    · simp only [f', dif_neg hu, dif_pos hv] at heq
      cases eSum.injective heq
    · simp only [f', dif_neg hu, dif_neg hv] at heq
      have := eSum.injective heq
      exact hgBp ⟨u, (hmem_choice u).resolve_left hu⟩ ⟨v, (hmem_choice v).resolve_left hv⟩
        huv (Sum.inr.inj this)
  · cases hc : eSum.symm c with
    | inl cA =>
      have hce : c = eSum (Sum.inl cA) := by rw [← hc, eSum.apply_symm_apply]
      rw [hce]
      have hbij : (cls f' (eSum (Sum.inl cA))).card =
          (univ.filter fun a : VA => gA a = cA).card := by
        refine card_bij (fun v hv => ⟨v, by
            by_contra hnot
            have hfv := (mem_filter.mp hv).2
            simp only [f', dif_neg hnot] at hfv
            cases eSum.injective hfv⟩) ?_ ?_ ?_
        · intro v hv
          have hfv := (mem_filter.mp hv).2
          have hvA : v ∈ VA := by
            by_contra hnot; simp only [f', dif_neg hnot] at hfv; cases eSum.injective hfv
          simp only [f', dif_pos hvA] at hfv
          exact mem_filter.mpr ⟨mem_univ _, Sum.inl.inj (eSum.injective hfv)⟩
        · intro v1 _ v2 _ h; exact congrArg Subtype.val h
        · intro a ha
          refine ⟨a.1, mem_filter.mpr ⟨mem_univ _, ?_⟩, Subtype.ext rfl⟩
          simp only [f', dif_pos a.2, (mem_filter.mp ha).2]
      rw [hbij, hgAsz cA]
    | inr cB =>
      have hce : c = eSum (Sum.inr cB) := by rw [← hc, eSum.apply_symm_apply]
      rw [hce]
      have hbij : (cls f' (eSum (Sum.inr cB))).card =
          (univ.filter fun a : B.erase y => gB a = cB).card := by
        refine card_bij (fun v hv => ⟨v, (hmem_choice v).resolve_left fun hvA => by
            have hfv := (mem_filter.mp hv).2
            simp only [f', dif_pos hvA] at hfv
            cases eSum.injective hfv⟩) ?_ ?_ ?_
        · intro v hv
          have hfv := (mem_filter.mp hv).2
          have hnot : v ∉ VA := fun hvA => by
            simp only [f', dif_pos hvA] at hfv; cases eSum.injective hfv
          simp only [f', dif_neg hnot] at hfv
          exact mem_filter.mpr ⟨mem_univ _, Sum.inr.inj (eSum.injective hfv)⟩
        · intro v1 _ v2 _ h; exact congrArg Subtype.val h
        · intro a ha
          have hnot : a.1 ∉ VA := fun h => hdisj_v a.1 h a.2
          refine ⟨a.1, mem_filter.mpr ⟨mem_univ _, ?_⟩, Subtype.ext rfl⟩
          simp only [f', dif_neg hnot]
          exact congrArg (fun x => eSum (Sum.inr x)) (by convert (mem_filter.mp ha).2)
      rw [hbij, hgBsz cB]

/-- **Hajnal-Szemerédi Theorem for `Δ(G) ≤ 4` (clean-room Kierstead-Kostochka 2008):**
Every finite simple graph with `Δ(G) ≤ r ≤ 4` and `|V| = s * (r + 1)` has an exact equitable
`(r + 1)`-coloring. (Covers `r = 0, 1, 2, 3, 4`!) -/
theorem hajnal_szemeredi_divisible_le4 :
    ∀ r : ℕ, r ≤ 4 →
    ∀ (W : Type) [Fintype W] [DecidableEq W] (adjW : W → W → Prop),
      (∀ u v, adjW u v → adjW v u) → (∀ v, ¬ adjW v v) →
      (∀ v, (univ.filter (adjW v)).card ≤ r) →
      ∀ s : ℕ, Fintype.card W = s * (r + 1) →
      ∃ f : W → Fin (r + 1), EquitableExact adjW s f := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih_r =>
    intro hr4 W _ _ adjW hsym hirr hdeg s hcard
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨fun _ => ⟨0, Nat.succ_pos 0⟩, fun u v huv => ?_, fun c => ?_⟩
      · have hpos : 1 ≤ (univ.filter (adjW u)).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, huv⟩⟩
        have := hdeg u; omega
      · have hc : c = ⟨0, Nat.succ_pos 0⟩ := Fin.ext (by omega)
        subst hc
        have : cls (fun _ : W => (⟨0, Nat.succ_pos 0⟩ : Fin 1)) ⟨0, Nat.succ_pos 0⟩ = univ := by
          ext v; simp [cls]
        rw [this, card_univ, hcard]; ring
    have hr_pos : 1 ≤ r := by omega
    -- Induct on number of ordered edges
    suffices hE : ∀ (m : ℕ) (adj : W → W → Prop),
        (univ.filter fun p : W × W => adj p.1 p.2).card = m →
        (∀ u v, adj u v → adj v u) → (∀ v, ¬ adj v v) →
        (∀ v, (univ.filter (adj v)).card ≤ r) →
        ∃ f : W → Fin (r + 1), EquitableExact adj s f by
      exact hE _ adjW rfl hsym hirr hdeg
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro adj hm hsym_a hirr_a hdeg_a
      by_cases hm0 : m = 0
      · refine equitableExact_of_edgeless (by omega) hcard fun u v huv => ?_
        have hpos : 1 ≤ (univ.filter fun p : W × W => adj p.1 p.2).card :=
          card_pos.mpr ⟨(u, v), mem_filter.mpr ⟨mem_univ _, huv⟩⟩
        omega
      have hEne : (univ.filter fun p : W × W => adj p.1 p.2).Nonempty := card_pos.mp (by omega)
      obtain ⟨⟨x0, y0⟩, hxy_mem⟩ := hEne
      have hxy : adj x0 y0 := (mem_filter.mp hxy_mem).2
      let adj0 : W → W → Prop := fun u v => adj u v ∧ ¬((u = x0 ∧ v = y0) ∨ (u = y0 ∧ v = x0))
      have hsym0 : ∀ u v, adj0 u v → adj0 v u := fun u v ⟨h1, h2⟩ =>
        ⟨hsym_a u v h1, fun h => h2 (by rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> [right; left] <;> exact ⟨h4, h3⟩)⟩
      have hirr0 : ∀ v, ¬ adj0 v v := fun v ⟨h1, _⟩ => hirr_a v h1
      have hdeg0 : ∀ v, (univ.filter (adj0 v)).card ≤ r := fun v =>
        (card_le_card fun w hw => mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2.1⟩).trans (hdeg_a v)
      have hlt_m : (univ.filter fun p : W × W => adj0 p.1 p.2).card < m := by
        rw [← hm]
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp =>
          mem_filter.mpr ⟨mem_univ p, (mem_filter.mp hp).2.1⟩, fun heq => ?_⟩)
        have hmem0 : (x0, y0) ∈ univ.filter fun p : W × W => adj0 p.1 p.2 := heq ▸ hxy_mem
        exact (mem_filter.mp hmem0).2.2 (Or.inl ⟨rfl, rfl⟩)
      obtain ⟨f0, hf0_prop, hf0_sz⟩ := ih_m _ (by convert hlt_m) adj0 rfl hsym0 hirr0
        (fun v => by convert hdeg0 v)
      have hne_or := exists_nearlyEq_of_minus_edge hsym_a hirr_a hdeg_a hxy hf0_sz
        (fun u v huv hne => hf0_prop u v ⟨huv, hne⟩)
      rcases hne_or with hex | ⟨f, cM, cP, hne⟩
      · exact hex
      by_cases hacc : Accessible adj f cM cP
      · exact lemma_2_1 hsym_a hirr_a hne hacc
      have hA_ge2 : 2 ≤ (univ.filter (Accessible adj f cM)).card :=
        acc_card_ge_two hsym_a hne hdeg_a hacc
      obtain ⟨W0, hW0_term, hW0_ne_cM⟩ := exists_terminal_ne hA_ge2
      have hW0_sz : (cls f W0).card = s :=
        hne.2.2.2.2 W0 hW0_ne_cM (fun h => hacc (h ▸ hW0_term.1))
      -- Either some solo vertex in W0 is movable in A \ {W0} (glue!), or Lemma 2.2 gives q + 1 ≤ m
      by_cases hmov : ∃ z ∈ cls f W0,
          (∃ y : W, ¬ Accessible adj f cM (f y) ∧ (cls f W0).filter (adj y) = {z}) ∧
          ∃ U : Fin (r + 1), Accessible adj f cM U ∧ U ≠ W0 ∧ Movable adj f z U
      · obtain ⟨z, hzW, ⟨y, hyB, hyuniq⟩, U, hUA, hUneW, hzmov⟩ := hmov
        -- Color G[B.erase y] equitably with q = Bcls.card colors via ih_r!
        let A : Finset (Fin (r + 1)) := univ.filter (Accessible adj f cM)
        let Bcls : Finset (Fin (r + 1)) := univ.filter fun c => ¬ Accessible adj f cM c
        let B : Finset W := univ.filter fun v => ¬ Accessible adj f cM (f v)
        have hsum_AB : A.card + Bcls.card = r + 1 := by
          have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (r + 1))))
            (p := Accessible adj f cM)
          simpa [A, Bcls] using this
        have hcP_Bcls : cP ∈ Bcls := mem_filter.mpr ⟨mem_univ cP, hacc⟩
        have hBcls_pos : 1 ≤ Bcls.card := card_pos.mpr ⟨cP, hcP_Bcls⟩
        have hBcls_lt : Bcls.card - 1 < r := by
          have : 2 ≤ A.card := hA_ge2
          omega
        have hB_card : B.card = Bcls.card * s + 1 := by
          have hBeq : B.card = ∑ U0 ∈ Bcls, (cls f U0).card := by
            rw [← card_biUnion]
            · congr 1; ext v; simp [B, Bcls, cls]
            · intro c1 _ c2 _ hcne'
              exact disjoint_left.mpr fun v h1 h2 => hcne' ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
          rw [hBeq, ← add_sum_erase Bcls (fun U0 => (cls f U0).card) hcP_Bcls, hne.2.2.2.1]
          have hrest : ∑ U0 ∈ Bcls.erase cP, (cls f U0).card = (Bcls.erase cP).card * s := by
            calc ∑ U0 ∈ Bcls.erase cP, (cls f U0).card
                = ∑ _U0 ∈ Bcls.erase cP, s := sum_congr rfl fun U0 hU0 => by
                  have hneP : U0 ≠ cP := (mem_erase.mp hU0).1
                  have hneM : U0 ≠ cM := fun h =>
                    (mem_filter.mp (mem_of_mem_erase hU0)).2 (h ▸ accessible_self)
                  exact hne.2.2.2.2 U0 hneM hneP
              _ = (Bcls.erase cP).card * s := by simp
          rw [hrest]
          have hcer := card_erase_add_one hcP_Bcls
          have : (Bcls.erase cP).card * s + s = Bcls.card * s := by rw [← hcer]; ring
          omega
        have hy_in_B : y ∈ B := mem_filter.mpr ⟨mem_univ y, hyB⟩
        let q' := Bcls.card - 1
        have hq'_succ : q' + 1 = Bcls.card := by omega
        let WB := {v : W // v ∈ B.erase y}
        let adjB : WB → WB → Prop := fun a b => adj a.1 b.1
        have hcardB : Fintype.card WB = s * (q' + 1) := by
          rw [Fintype.card_coe, card_erase_of_mem hy_in_B, hB_card, hq'_succ, mul_comm]; omega
        have hdegB : ∀ a : WB, (univ.filter (adjB a)).card ≤ q' := by
          intro a
          have haB : ¬ Accessible adj f cM (f a.1) := (mem_filter.mp (mem_erase.mp a.2).2).2
          have hhitA : A.card ≤ (univ.filter (fun w => Accessible adj f cM (f w) ∧ adj a.1 w)).card := by
            have hsub : A ⊆ (univ.filter (fun w => Accessible adj f cM (f w) ∧ adj a.1 w)).image f := by
              intro U0 hU0
              by_contra hnot
              have hfree : Movable adj f a.1 U0 := fun w hw hadj =>
                hnot (mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ w,
                  ⟨by rw [(mem_filter.mp hw).2]; exact (mem_filter.mp hU0).2, hadj⟩⟩, (mem_filter.mp hw).2⟩)
              exact haB (accessible_step (mem_filter.mp hU0).2 ⟨a.1, mem_filter.mpr ⟨mem_univ _, rfl⟩, hfree⟩)
            exact (card_le_card hsub).trans card_image_le
          have hmapB : (univ.filter (adjB a)).card ≤
              (univ.filter (fun w => ¬ Accessible adj f cM (f w) ∧ adj a.1 w)).card := by
            refine card_le_card_of_injOn Subtype.val ?_ ?_
            · intro b hb
              have hadj := (mem_filter.mp hb).2
              exact mem_filter.mpr ⟨mem_univ b.1,
                ⟨(mem_filter.mp (mem_erase.mp b.2).2).2, hadj⟩⟩
            · intro b1 _ b2 _ h; exact Subtype.ext h
          have hdisj : Disjoint (univ.filter (fun w => Accessible adj f cM (f w) ∧ adj a.1 w))
              (univ.filter (fun w => ¬ Accessible adj f cM (f w) ∧ adj a.1 w)) :=
            disjoint_left.mpr fun w h1 h2 => (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
          have hsub_all : univ.filter (fun w => Accessible adj f cM (f w) ∧ adj a.1 w) ∪
              univ.filter (fun w => ¬ Accessible adj f cM (f w) ∧ adj a.1 w) ⊆
              univ.filter (adj a.1) := fun w hw => by
            rcases mem_union.mp hw with h1 | h2
            · exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp h1).2.2⟩
            · exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp h2).2.2⟩
          have := (card_le_card hsub_all).trans (hdeg_a a.1)
          rw [card_union_of_disjoint hdisj] at this
          omega
        obtain ⟨gB0, hgB0p, hgB0sz⟩ :=
          ih_r q' hBcls_lt (by omega) WB adjB (fun _ _ h => hsym_a _ _ h) (fun _ h => hirr_a _ h)
            hdegB s hcardB
        let eQ : Fin (q' + 1) ≃ Fin Bcls.card := finCongr hq'_succ
        have hB_col :
            ∃ gB : (B.erase y) → Fin Bcls.card,
              (∀ a b : B.erase y, adj a.1 b.1 → gB a ≠ gB b) ∧
              (∀ c : Fin Bcls.card, (univ.filter fun a : B.erase y => gB a = c).card = s) :=
          ⟨fun a => eQ (gB0 a), fun a b hab heq => hgB0p a b hab (eQ.injective heq), fun c => by
            have := hgB0sz (eQ.symm c)
            convert this using 2
            ext a; simp [cls, Equiv.eq_symm_apply]⟩
        exact first_transformation_glue hsym_a hirr_a hne hacc hW0_term hW0_ne_cM hUA hUneW
          hzW hzmov hyB hyuniq hB_col
      · push Not at hmov
        have ⟨_, hqm, hSy⟩ := lemma_2_2 hsym_a hne hdeg_a hacc hW0_term.1 hW0_sz hmov
        let A : Finset (Fin (r + 1)) := univ.filter (Accessible adj f cM)
        let Bcls : Finset (Fin (r + 1)) := univ \ A
        let B : Finset W := univ.filter fun y => f y ∈ Bcls
        have hsum_AQ : A.card + Bcls.card = r + 1 := by
          have := card_sdiff_add_card_eq_card (subset_univ A)
          simp only [card_univ, Fintype.card_fin] at this
          change Bcls.card + A.card = r + 1 at this
          omega
        -- Show q = Bcls.card >= 2 (since q = 1 forces e(W0, B) = s + 1 <= s!)
        have hq_ge2 : 2 ≤ Bcls.card := by
          have hcP_B : cP ∈ Bcls := mem_sdiff.mpr ⟨mem_univ cP, fun h => hacc (mem_filter.mp h).2⟩
          have hq_pos : 1 ≤ Bcls.card := card_pos.mpr ⟨cP, hcP_B⟩
          by_contra hlt2
          have hq1 : Bcls.card = 1 := by omega
          have hBcls_eq : Bcls = {cP} := by
            obtain ⟨a, ha⟩ := card_eq_one.mp hq1
            have hm' : cP ∈ ({a} : Finset (Fin (r + 1))) := ha ▸ hcP_B
            rw [← mem_singleton.mp hm'] at ha
            exact ha
          have hB_eq : B = cls f cP := by ext y; simp [B, hBcls_eq, cls]
          have hA_eq_r : A.card = r := by omega
          -- Every y in B has deg_B(y) = 0, so soloA.card >= A.card = r, i.e., |N_W0(y)| = 1!
          have hall_solo : ∀ y ∈ B, ((cls f W0).filter (adj y)).card = 1 := by
            intro y hy
            have hy_all : ∀ U ∈ A, 1 ≤ ((cls f U).filter (adj y)).card := by
              intro U hU
              by_contra h0
              have hfree : Movable adj f y U := fun w hw hadj => by
                have := card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hadj⟩⟩; omega
              exact (mem_sdiff.mp (mem_filter.mp hy).2).2
                (mem_filter.mpr ⟨mem_univ _, accessible_step (mem_filter.mp hU).2
                  ⟨y, mem_filter.mpr ⟨mem_univ _, rfl⟩, hfree⟩⟩)
            have hsum_le : ∑ U ∈ A, ((cls f U).filter (adj y)).card ≤ r := by
              have h1 : ∑ U ∈ A, ((cls f U).filter (adj y)).card =
                  (univ.filter (fun w => f w ∈ A ∧ adj y w)).card := by
                rw [← card_biUnion]
                · congr 1; ext w; simp [cls]
                · intro c1 _ c2 _ hcne'
                  exact disjoint_left.mpr fun w h1 h2 =>
                    hcne' ((mem_filter.mp (mem_filter.mp h1).1).2.symm.trans (mem_filter.mp (mem_filter.mp h2).1).2)
              rw [h1]
              exact (card_le_card fun w hw => mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hw).2.2⟩).trans (hdeg_a y)
            have hW0_A : W0 ∈ A := mem_filter.mpr ⟨mem_univ W0, hW0_term.1⟩
            have hge_W0 := hy_all W0 hW0_A
            have hrest_ge : (A.erase W0).card ≤ ∑ U ∈ A.erase W0, ((cls f U).filter (adj y)).card := by
              calc (A.erase W0).card = ∑ _U ∈ A.erase W0, 1 := by simp
                _ ≤ ∑ U ∈ A.erase W0, ((cls f U).filter (adj y)).card :=
                    sum_le_sum fun U hU => hy_all U (mem_of_mem_erase hU)
            have hcer := card_erase_add_one hW0_A
            have hsplit := add_sum_erase A (fun U => ((cls f U).filter (adj y)).card) hW0_A
            omega
          -- Therefore every z in cls f W0 with a neighbor in B is solo, so deg_B(z) <= q = 1!
          have hdegB_z : ∀ z ∈ cls f W0, (B.filter (adj z)).card ≤ 1 := by
            intro z hz
            by_cases hne_z : (B.filter (adj z)).Nonempty
            · obtain ⟨y, hy⟩ := hne_z
              have hyB : y ∈ B := (mem_filter.mp hy).1
              have hyz : adj y z := hsym_a z y (mem_filter.mp hy).2
              have h1 := hall_solo y hyB
              obtain ⟨z0, hz0⟩ := card_eq_one.mp h1
              have hz_in : z ∈ (cls f W0).filter (adj y) := mem_filter.mpr ⟨hz, hyz⟩
              rw [hz0, mem_singleton] at hz_in
              subst hz_in
              have hhit_other : ∀ U ∈ A.erase W0, 1 ≤ ((cls f U).filter (adj z)).card := by
                intro U hU
                have hnm := hmov z hz ⟨y, fun ha => (mem_sdiff.mp (mem_filter.mp hyB).2).2
                  (mem_filter.mpr ⟨mem_univ _, ha⟩), hz0⟩ U
                  (mem_filter.mp (mem_of_mem_erase hU)).2 (mem_erase.mp hU).1
                by_contra h0; apply hnm
                intro w hw hadj; have := card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hadj⟩⟩; omega
              have hdegA : A.card - 1 ≤ (univ.filter (fun w => f w ∈ A ∧ adj z w)).card := by
                have hsub : A.erase W0 ⊆ (univ.filter (fun w => f w ∈ A ∧ adj z w)).image f := by
                  intro U hU
                  obtain ⟨w, hw⟩ := card_pos.mp (hhit_other U hU)
                  exact mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ w,
                    ⟨by rw [(mem_filter.mp (mem_filter.mp hw).1).2]; exact mem_of_mem_erase hU,
                      (mem_filter.mp hw).2⟩⟩, (mem_filter.mp (mem_filter.mp hw).1).2⟩
                have := (card_le_card hsub).trans card_image_le
                rwa [card_erase_of_mem (mem_filter.mpr ⟨mem_univ W0, hW0_term.1⟩)] at this
              have hdisj : Disjoint (B.filter (adj z)) (univ.filter (fun w => f w ∈ A ∧ adj z w)) :=
                disjoint_left.mpr fun w h1 h2 =>
                  (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h1).1).2).2 (mem_filter.mp h2).2.1
              have hsub_all : B.filter (adj z) ∪ univ.filter (fun w => f w ∈ A ∧ adj z w) ⊆
                  univ.filter (adj z) := fun w hw => by
                rcases mem_union.mp hw with h1 | h2
                · exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp h1).2⟩
                · exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp h2).2.2⟩
              have := (card_le_card hsub_all).trans (hdeg_a z)
              rw [card_union_of_disjoint hdisj] at this
              omega
            · rw [not_nonempty_iff_eq_empty.mp hne_z, card_empty]; omega
          -- Double count E(B, W0): s + 1 = |B| <= E <= |W0| * 1 = s!
          let EBW : Finset (W × W) := (B ×ˢ cls f W0).filter fun p => adj p.1 p.2
          have hlb : B.card ≤ EBW.card := by
            have heq_sum : EBW.card = ∑ y ∈ B, ((cls f W0).filter (adj y)).card := by
              simp only [EBW, card_eq_sum_ones, sum_filter, sum_product]
            rw [heq_sum]
            exact le_of_eq (calc B.card = ∑ _y ∈ B, 1 := by simp
              _ = ∑ y ∈ B, ((cls f W0).filter (adj y)).card :=
                  sum_congr rfl fun y hy => (hall_solo y hy).symm)
          have hub : EBW.card ≤ (cls f W0).card := by
            have : EBW.card = ∑ z ∈ cls f W0, (B.filter (adj z)).card := by
              have h1 : EBW.card = ∑ z ∈ cls f W0, (B.filter (fun y => adj y z)).card := by
                simp only [EBW, card_eq_sum_ones, sum_filter, sum_product_right]
              rw [h1]
              refine sum_congr rfl fun z _ => by
                congr 1; ext y; simp only [mem_filter]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hsym_a y z h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hsym_a z y h2⟩⟩
            rw [this]
            calc ∑ z ∈ cls f W0, (B.filter (adj z)).card
                ≤ ∑ _z ∈ cls f W0, 1 := sum_le_sum hdegB_z
              _ = (cls f W0).card := by simp
          rw [hB_eq, hne.2.2.2.1] at hlb
          rw [hW0_sz] at hub
          omega
        -- q >= 2 and q + 1 <= m = A.card - 1 gives r = q + m >= 5, contradicting r <= 4!
        have hqm' : Bcls.card + 1 ≤ A.card - 1 := hqm
        omega

/-- **General Hajnal-Szemerédi Theorem for `Δ(G) ≤ r ≤ 4`:**
Every finite simple graph with max degree `≤ r ≤ 4` admits a proper `(r + 1)`-coloring with
every color class of size `≤ ⌈|V| / (r + 1)⌉`. -/
theorem hajnal_szemeredi_le4 {r : ℕ} (hr4 : r ≤ 4)
    {U : Type} [Fintype U] [DecidableEq U] (adj : U → U → Prop)
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v)
    (hdeg : ∀ v, (univ.filter (adj v)).card ≤ r) :
    ∃ f : U → Fin (r + 1), Proper adj f ∧
      ∀ c : Fin (r + 1), (cls f c).card ≤ (Fintype.card U + r) / (r + 1) :=
  equitable_of_divisible r (hajnal_szemeredi_divisible_le4 r hr4) adj hsym hirr hdeg

end E19KK2008


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n L
  dsimp only
  intro hn hlin htri ⟨Δ, hΔ4, hdg, hcap, hsum_lb⟩ hopt
  let L3 : Finset (Finset (Fin n)) := L.filter fun b => 3 ≤ b.card
  let q : ℕ := Δ + 1
  have hq1 : 1 ≤ q := Nat.succ_pos Δ
  let adj : L3 → L3 → Prop := fun A B => A ≠ B ∧ (A.1 ∩ B.1).Nonempty
  have hsym : ∀ A B : L3, adj A B → adj B A := fun _ _ ⟨hne, hinter⟩ =>
    ⟨hne.symm, by rwa [Finset.inter_comm]⟩
  have hirr : ∀ A : L3, ¬ adj A A := fun _ ⟨hne, _⟩ => hne rfl
  have hdeg : ∀ A : L3, (Finset.univ.filter (adj A)).card ≤ Δ := by
    intro A
    have hcard_eq : (Finset.univ.filter (adj A)).card =
        ((L3.erase A.1).filter fun b => (A.1 ∩ b).Nonempty).card := by
      refine Finset.card_bij (fun B _ => B.1) ?_ ?_ ?_
      · intro B hB
        have ⟨hne, hinter⟩ := (Finset.mem_filter.mp hB).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), B.2⟩, hinter⟩
      · intro B1 _ B2 _ h; exact Subtype.ext h
      · intro b hb
        have hb' := Finset.mem_filter.mp hb
        have hb_er := Finset.mem_erase.mp hb'.1
        exact ⟨⟨b, hb_er.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨fun h => hb_er.1 (congrArg Subtype.val h).symm, hb'.2⟩⟩, rfl⟩
    rw [hcard_eq]
    exact hdg A.1 A.2
  have hlin_deg : ∀ b ∈ L3, ∑ v ∈ b, (L3.filter fun a => v ∈ a).card =
      3 + ((L3.erase b).filter fun a => (b ∩ a).Nonempty).card := by
    intro b hb
    have hb_card : b.card = 3 := by
      have h3 := (Finset.mem_filter.mp hb).2
      have hle := htri b (Finset.mem_filter.mp hb).1
      omega
    have hsplit : ∀ v ∈ b, (L3.filter fun a => v ∈ a).card =
        1 + ((L3.erase b).filter fun a => v ∈ a).card := by
      intro v hv
      have heq_s : L3.filter (fun a => v ∈ a) = insert b ((L3.erase b).filter fun a => v ∈ a) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        by_cases hab : a = b
        · subst hab; simp [hb, hv]
        · simp [hab]
      rw [heq_s, Finset.card_insert_of_notMem (by simp)]
      omega
    calc ∑ v ∈ b, (L3.filter fun a => v ∈ a).card
        = ∑ v ∈ b, (1 + ((L3.erase b).filter fun a => v ∈ a).card) :=
          Finset.sum_congr rfl hsplit
      _ = b.card + ∑ v ∈ b, ((L3.erase b).filter fun a => v ∈ a).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = 3 + ∑ a ∈ L3.erase b, (b ∩ a).card := by
          rw [hb_card]; congr 1
          calc ∑ v ∈ b, ((L3.erase b).filter fun a => v ∈ a).card
              = ∑ v ∈ b, ∑ a ∈ L3.erase b, (if v ∈ a then 1 else 0) :=
                Finset.sum_congr rfl fun v _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            _ = ∑ a ∈ L3.erase b, ∑ v ∈ b, (if v ∈ a then 1 else 0) := Finset.sum_comm
            _ = ∑ a ∈ L3.erase b, (b ∩ a).card := Finset.sum_congr rfl fun a _ => by
                rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
                congr 1
      _ = 3 + ((L3.erase b).filter fun a => (b ∩ a).Nonempty).card := by
          congr 1
          have hterm : ∀ a ∈ L3.erase b, (b ∩ a).card = (if (b ∩ a).Nonempty then 1 else 0) := by
            intro a ha
            have hne : b ≠ a := (Finset.mem_erase.mp ha).1.symm
            have hle1 := hlin b (Finset.mem_filter.mp hb).1 a
              (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).1 hne
            by_cases hne_i : (b ∩ a).Nonempty
            · have hpos : 0 < (b ∩ a).card := Finset.card_pos.mpr hne_i
              rw [if_pos hne_i]; omega
            · rw [if_neg hne_i, Finset.not_nonempty_iff_eq_empty.mp hne_i, Finset.card_empty]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  obtain ⟨c3, hc3prop, hc3bal⟩ :=
    E19KK2008.hajnal_szemeredi_le4 hΔ4 adj hsym hirr
      (fun A => by
        have h := hdeg A
        have heq_f : @Finset.filter L3 (adj A) (fun a => Classical.propDecidable (adj A a)) Finset.univ =
            Finset.univ.filter (adj A) := by
          ext B; simp
        rwa [heq_f])
  exfalso
  apply hopt
  refine ⟨q, c3, hq1, fun A B hne hinter => hc3prop A B ⟨hne, hinter⟩, ?_, ?_⟩
  · intro c
    let Fc : Finset L3 := L3.attach.filter fun B => c3 B = c
    have hFc_card : Fc.card ≤ (L3.card + Δ) / (Δ + 1) := by
      have heq_f : Fc = E19KK2008.cls c3 c := by
        ext B; simp [Fc, E19KK2008.cls]
      rw [heq_f]
      simpa [Fintype.card_coe] using hc3bal c
    have hU_le : (Fc.biUnion fun B => B.1).card ≤ 3 * ((L3.card + Δ) / (Δ + 1)) := by
      calc (Fc.biUnion fun B => B.1).card
          ≤ ∑ B ∈ Fc, B.1.card := Finset.card_biUnion_le
        _ ≤ ∑ _B ∈ Fc, 3 := Finset.sum_le_sum fun B _ => htri B.1 (Finset.mem_filter.mp B.2).1
        _ = Fc.card * 3 := by simp
        _ ≤ 3 * ((L3.card + Δ) / (Δ + 1)) := by omega
    have hcap' : 2 * q + (Fc.biUnion fun B => B.1).card + 1 ≤ n := by
      change 2 * (Δ + 1) + 3 * ((L3.card + Δ) / (Δ + 1)) + 1 ≤ n at hcap
      omega
    exact hcap'
  · intro c
    let Fc : Finset L3 := L3.attach.filter fun B => c3 B = c
    let Uc : Finset (Fin n) := Fc.biUnion fun B => B.1
    have hFc_card : Fc.card ≤ (L3.card + Δ) / (Δ + 1) := by
      have heq_f : Fc = E19KK2008.cls c3 c := by
        ext B; simp [Fc, E19KK2008.cls]
      rw [heq_f]
      simpa [Fintype.card_coe] using hc3bal c
    have hpw : (Fc : Set L3).PairwiseDisjoint (fun B => B.1) := by
      intro A hA B hB hne
      by_contra hnd
      rw [Finset.not_disjoint_iff_nonempty_inter] at hnd
      have hcol_ne := hc3prop A B ⟨hne, hnd⟩
      have hcA : c3 A = c := (Finset.mem_filter.mp hA).2
      have hcB : c3 B = c := (Finset.mem_filter.mp hB).2
      exact hcol_ne (hcA.trans hcB.symm)
    have hterm : ∀ v : Fin n, ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) =
        (L3.filter fun b => v ∈ b).card := by
      intro v
      calc ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2)
          = ∑ _b ∈ L3.filter (fun b => v ∈ b), 1 := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hb3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
            have hble := htri b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
            omega
        _ = (L3.filter fun b => v ∈ b).card := by simp
    have hsum_all : ∑ v : Fin n, ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) = 3 * L3.card := by
      simp_rw [hterm]
      calc ∑ v : Fin n, (L3.filter fun b => v ∈ b).card
          = ∑ v : Fin n, ∑ b ∈ L3, (if v ∈ b then 1 else 0) :=
            Finset.sum_congr rfl fun v _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        _ = ∑ b ∈ L3, ∑ v : Fin n, (if v ∈ b then 1 else 0) := Finset.sum_comm
        _ = ∑ b ∈ L3, b.card := Finset.sum_congr rfl fun b _ => by
            simp [Finset.sum_ite_mem]
        _ = ∑ _b ∈ L3, 3 := Finset.sum_congr rfl fun b hb => by
            have hb3 := (Finset.mem_filter.mp hb).2
            have hble := htri b (Finset.mem_filter.mp hb).1
            omega
        _ = 3 * L3.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_in : ∑ v ∈ Uc, ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) ≤
        (3 + Δ) * ((L3.card + Δ) / (Δ + 1)) := by
      calc ∑ v ∈ Uc, ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2)
          = ∑ v ∈ Uc, (L3.filter fun b => v ∈ b).card :=
            Finset.sum_congr rfl fun v _ => hterm v
        _ = ∑ B ∈ Fc, ∑ v ∈ B.1, (L3.filter fun b => v ∈ b).card := by
            exact Finset.sum_biUnion hpw
        _ ≤ ∑ _B ∈ Fc, (3 + Δ) := Finset.sum_le_sum fun B _ => by
            rw [hlin_deg B.1 B.2]
            have := hdg B.1 B.2
            change ((L3.erase B.1).filter fun a => (B.1 ∩ a).Nonempty).card ≤ Δ at this
            omega
        _ = Fc.card * (3 + Δ) := by simp
        _ ≤ ((L3.card + Δ) / (Δ + 1)) * (3 + Δ) := Nat.mul_le_mul_right (3 + Δ) hFc_card
        _ = (3 + Δ) * ((L3.card + Δ) / (Δ + 1)) := by ring
    have hsplit : ∑ v ∈ Finset.univ \ Uc, ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) +
        ∑ v ∈ Uc, ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) =
        ∑ v : Fin n, ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) :=
      Finset.sum_sdiff (Finset.subset_univ Uc)
    change q ≤ ∑ v ∈ Finset.univ \ Uc, ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2)
    change (Δ + 1) + (3 + Δ) * ((L3.card + Δ) / (Δ + 1)) ≤ 3 * L3.card at hsum_lb
    omega
