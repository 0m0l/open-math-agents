import OMAStatements.S_oeis_a079402
import Mathlib

namespace OMA.Aux079402

open OMA.S_oeis_a079402
open Finset

abbrev N (n : ℕ) := Fin (n*n)
abbrev G (n : ℕ) := Fin n × Fin n
abbrev Av := AvoidingPermutations

def Ext {n : ℕ} (p : G n ≃ N n) : Prop :=
  (∀ b, StrictMono fun a => p (a,b)) ∧ (∀ a, StrictMono fun b => p (a,b))
abbrev Tab (n : ℕ) := {p : G n ≃ N n // Ext p}

def turn {n : ℕ} : G n ≃ G n := Equiv.prodCongr (Equiv.refl _) Fin.revPerm
@[simp] lemma turn_apply {n : ℕ} (a b : Fin n) : turn (a,b)=(a,b.rev) := rfl
@[simp] lemma turn_symm_apply {n : ℕ} (a b : Fin n) : turn.symm (a,b)=(a,b.rev) := rfl

def labeling {n : ℕ} (s : Equiv.Perm (N n)) (e : N n ≃ G n) : Prop :=
  ∀ i j, i<j → (s i<s j → (e i).1<(e j).1) ∧ (s j<s i → (e i).2<(e j).2)

def ends {n : ℕ} (v : N n → N n) (j : N n) (k : ℕ) : Prop :=
  ∃ a : Fin (k+1) → N n, StrictMono a ∧ StrictMono (v ∘ a) ∧ a (Fin.last k)=j

lemma snoc_mono {α : Type*} [LinearOrder α] {k : ℕ} {f : Fin (k+1) → α}
    (hf : StrictMono f) {x : α} (hx : f (Fin.last k)<x) : StrictMono (Fin.snoc f x) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => exact False.elim (lt_irrefl _ hij)
    | cast i => simpa using (hf.monotone (Fin.le_last i)).trans_lt hx
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact False.elim ((Fin.le_last _).not_gt hij)
    | cast i => simpa using hf (Fin.castSucc_lt_castSucc_iff.mp hij)

lemma ends_step {n k : ℕ} {v : N n → N n} {i j : N n}
    (h : ends v i k) (hij : i<j) (hv : v i<v j) : ends v j (k+1) := by
  obtain ⟨a,ha,hm,hl⟩ := h
  refine ⟨Fin.snoc a j,snoc_mono ha (hl ▸ hij),?_,by simp⟩
  have he : v ∘ Fin.snoc a j = Fin.snoc (v ∘ a) (v j) := by
    funext x; induction x using Fin.lastCases <;> simp [Function.comp_def]
  rw [he]
  exact snoc_mono hm (by simpa [hl] using hv)

def boundedPaths {n : ℕ} (v : N n → N n) := ¬ ∃ a : Fin (n+1) → N n, StrictMono a ∧ StrictMono (v ∘ a)

noncomputable def rank {n : ℕ} (v : N n → N n) (j : N n) : ℕ := by
  classical exact Nat.findGreatest (ends v j) n

lemma ends_zero {n : ℕ} (v : N n → N n) (j : N n) : ends v j 0 :=
  ⟨fun _ => j,fun i k h => by omega,fun i k h => by omega,rfl⟩
lemma rank_ends {n : ℕ} (v : N n → N n) (j : N n) : ends v j (rank v j) := by
  classical exact Nat.findGreatest_spec (Nat.zero_le n) (ends_zero v j)
lemma rank_lt {n : ℕ} {v : N n → N n} (h : boundedPaths v) (j : N n) : rank v j<n := by
  classical
  have hle : rank v j≤n := Nat.findGreatest_le _
  refine lt_of_le_of_ne hle fun he => ?_
  obtain ⟨a,ha,hm,_⟩ := he ▸ rank_ends v j
  exact h ⟨a,ha,hm⟩

lemma rank_inc {n : ℕ} {v : N n → N n} (h : boundedPaths v) {i j : N n}
    (hij : i<j) (hv : v i<v j) : rank v i<rank v j := by
  classical exact Nat.le_findGreatest (rank_lt h i) (ends_step (rank_ends v i) hij hv)

lemma has_label {n : ℕ} (s : Av n) : ∃ e, labeling s.val e := by
  let w := fun i => (s.val i).rev
  have ha : boundedPaths (s.val : N n → N n) := fun ⟨a,ha,hm⟩ => s.property ⟨a,ha,Or.inl hm⟩
  have hb : boundedPaths w := fun ⟨a,ha,hm⟩ => s.property ⟨a,ha,Or.inr (fun _ _ hij => Fin.rev_lt_rev.mp (hm hij))⟩
  let e : N n → G n := fun i => (⟨rank s.val i,rank_lt ha i⟩,⟨rank w i,rank_lt hb i⟩)
  have hd : ∀ i j, i<j → (s.val i<s.val j → (e i).1<(e j).1) ∧ (s.val j<s.val i → (e i).2<(e j).2) :=
    fun _ _ hij => ⟨fun hv => rank_inc ha hij hv,fun hv => rank_inc hb hij (Fin.rev_lt_rev.mpr hv)⟩
  have dne : ∀ i j, i<j → e i≠e j := by
    intro i j hij he
    rcases lt_or_gt_of_ne (s.val.injective.ne hij.ne) with h|h
    · exact ((hd i j hij).1 h).ne (congrArg Prod.fst he)
    · exact ((hd i j hij).2 h).ne (congrArg Prod.snd he)
  refine ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp [G,N]⟩),hd⟩
  intro i j he
  exact le_antisymm (le_of_not_gt fun h => dne _ _ h he.symm) (le_of_not_gt fun h => dne _ _ h he)

lemma rowLT {n : ℕ} {s : Equiv.Perm (N n)} {e : N n ≃ G n} (h : labeling s e)
    {a c b : Fin n} (hac : a<c) : e.symm (a,b)<e.symm (c,b) ∧ s (e.symm (a,b))<s (e.symm (c,b)) := by
  let i := e.symm (a,b)
  let j := e.symm (c,b)
  have hne : i≠j := e.symm.injective.ne (fun hh => hac.ne (congrArg Prod.fst hh))
  have hn := s.injective.ne hne
  have hi : i<j := by
    apply lt_of_le_of_ne _ hne
    by_contra! hji
    rcases lt_or_gt_of_ne hn with hv|hv
    · simpa [i,j] using (h j i hji).2 hv
    · have hh := (h j i hji).1 hv
      simp [i,j] at hh
      exact hac.not_gt hh
  refine ⟨hi,lt_of_le_of_ne ?_ hn⟩
  by_contra! hv
  simpa [i,j] using (h i j hi).2 hv

lemma colLT {n : ℕ} {s : Equiv.Perm (N n)} {e : N n ≃ G n} (h : labeling s e)
    {a b c : Fin n} (hbc : b<c) : e.symm (a,b)<e.symm (a,c) ∧ s (e.symm (a,c))<s (e.symm (a,b)) := by
  let i := e.symm (a,b)
  let j := e.symm (a,c)
  have hne : i≠j := e.symm.injective.ne (fun hh => hbc.ne (congrArg Prod.snd hh))
  have hn := s.injective.ne hne
  have hi : i<j := by
    apply lt_of_le_of_ne _ hne
    by_contra! hji
    rcases lt_or_gt_of_ne hn with hv|hv
    · have hh := (h j i hji).2 hv
      simp [i,j] at hh
      exact hbc.not_gt hh
    · simpa [i,j] using (h j i hji).1 hv
  refine ⟨hi,lt_of_le_of_ne ?_ hn.symm⟩
  by_contra! hv
  simpa [i,j] using (h i j hi).1 hv

lemma unique_label {n : ℕ} {s : Equiv.Perm (N n)} {e d : N n ≃ G n}
    (h : labeling s e) (h' : labeling s d) : e=d := by
  ext i : 1
  obtain ⟨⟨a,b⟩,rfl⟩ := e.symm.surjective i
  have ha : StrictMono (fun t => (d (e.symm (t,b))).1) := fun _ _ hh =>
    (h' _ _ (rowLT h hh).1).1 (rowLT h hh).2
  have hb : StrictMono (fun t => (d (e.symm (a,t))).2) := fun _ _ hh =>
    (h' _ _ (colLT h hh).1).2 (colLT h hh).2
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (congrFun ha.eq_id a).symm (congrFun hb.eq_id b).symm

lemma ext_mono {n : ℕ} (p : Tab n) {a b c d : Fin n} (ha : a≤c) (hb : b≤d) :
    p.val (a,b)≤p.val (c,d) :=
  ((p.property.1 b).monotone ha).trans ((p.property.2 c).monotone hb)

noncomputable def lab {n : ℕ} (s : Av n) := Classical.choose (has_label s)
lemma lab_ok {n : ℕ} (s : Av n) : labeling s.val (lab s) := Classical.choose_spec (has_label s)

noncomputable def tabs {n : ℕ} (s : Av n) : Tab n × Tab n :=
  (⟨(lab s).symm,fun b _ _ h => (rowLT (lab_ok s) h).1, fun a _ _ h => (colLT (lab_ok s) h).1⟩,
   ⟨(turn.trans (lab s).symm).trans s.val, fun b _ _ h => (rowLT (lab_ok s) h).2,
       fun a _ _ h => (colLT (lab_ok s) (Fin.rev_lt_rev.mpr h)).2⟩)

def fromTabs {n : ℕ} (p q : Tab n) : Equiv.Perm (N n) :=
  (p.val.symm.trans turn).trans q.val

lemma from_ok {n : ℕ} (p q : Tab n) : labeling (fromTabs p q) p.val.symm := by
  intro i j
  obtain ⟨⟨a,b⟩,rfl⟩ := p.val.surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := p.val.surjective j
  simp only [fromTabs,Equiv.trans_apply,Equiv.symm_apply_apply,turn_apply]
  intro hij
  constructor
  · intro h
    by_contra! hca
    have hbd : b<d := lt_of_not_ge (fun hdb => hij.not_ge (ext_mono p hca hdb))
    exact h.not_ge (ext_mono q hca (Fin.rev_le_rev.mpr hbd.le))
  · intro h
    by_contra! hdb
    have hac : a<c := lt_of_not_ge (fun hca => hij.not_ge (ext_mono p hca hdb))
    exact h.not_ge (ext_mono q hac.le (Fin.rev_le_rev.mpr hdb))

lemma avoiding {n : ℕ} {s : Equiv.Perm (N n)} {e : N n ≃ G n} (hl : labeling s e) :
    ¬ HasLongMonotoneSubsequence n s := by
  rintro ⟨a,ha,hm|hm⟩
  · have h : StrictMono (fun j => (e (a j)).1) := fun _ _ hij => (hl _ _ (ha hij)).1 (hm hij)
    simpa using Fintype.card_le_of_injective _ h.injective
  · have h : StrictMono (fun j => (e (a j)).2) := fun _ _ hij => (hl _ _ (ha hij)).2 (hm hij)
    simpa using Fintype.card_le_of_injective _ h.injective

noncomputable def ofTabs {n : ℕ} (p : Tab n × Tab n) : Av n :=
  ⟨fromTabs p.1 p.2, avoiding (from_ok p.1 p.2)⟩

noncomputable def codeEquiv (n : ℕ) : Av n ≃ Tab n × Tab n where
  toFun := tabs
  invFun := ofTabs
  left_inv s := by
    apply Subtype.ext
    ext i
    obtain ⟨⟨a,b⟩,rfl⟩ := (lab s).symm.surjective i
    simp [ofTabs,fromTabs,tabs]
  right_inv t := by
    rcases t with ⟨p,q⟩
    have he : lab (ofTabs (p,q))=p.val.symm :=
      unique_label (lab_ok _) (from_ok p q)
    apply Prod.ext
    · apply Subtype.ext
      change (lab _).symm=p.val
      rw [he];rfl
    · apply Subtype.ext
      apply Equiv.ext
      intro x
      rcases x with ⟨a,b⟩
      change fromTabs p q ((lab (ofTabs (p,q))).symm (turn (a,b)))=q.val (a,b)
      simp [he,fromTabs]

lemma grid_square (n : ℕ) : Nat.card (Av n) = (Nat.card (Tab n))^2 := by
  simpa [Nat.card_prod,pow_two] using Nat.card_congr (codeEquiv n)

def cells {n : ℕ} (h : Fin n → ℕ) : Set (G n) := {x | x.2.val<h x.1}

def legal {n k : ℕ} (h : Fin n → ℕ) (p : Fin k → G n) : Prop :=
  Set.range p=cells h ∧ ∀ i j, i<j → ¬p j≤p i
abbrev Paths {n : ℕ} (k : ℕ) (h : Fin n → ℕ) := {p : Fin k → G n // legal h p}

lemma path_inj {n k : ℕ} {h : Fin n → ℕ} {p : Fin k → G n} (hp : legal h p) : Function.Injective p := by
  intro i j he
  rcases lt_trichotomy i j with hl|hl|hl
  · exact False.elim (hp.2 i j hl he.ge)
  · exact hl
  · exact False.elim (hp.2 j i hl he.le)

lemma tab_legal {n : ℕ} (p : Tab n) : legal (fun _ => n) p.val.symm := by
  refine ⟨by ext x; simp [cells,x.2.isLt],?_⟩
  intro i j hij h
  rcases he : p.val.symm i with ⟨a,b⟩
  rcases he' : p.val.symm j with ⟨c,d⟩
  rw [he,he'] at h
  have hh := ext_mono p h.1 h.2
  rw [← he,← he'] at hh
  simpa using hij.not_ge (by simpa using hh)

noncomputable def pathMap {n : ℕ} (p : Paths (n*n) (fun _ : Fin n => n)) : N n ≃ G n :=
  Equiv.ofBijective p.val ⟨path_inj p.property,fun b => by
    have h := p.property.1
    exact (Set.ext_iff.mp h b).mpr b.2.isLt⟩

lemma path_order {n : ℕ} (p : Paths (n*n) (fun _ : Fin n => n)) {x y : G n} (hx : x<y) :
    (pathMap p).symm x<(pathMap p).symm y := by
  have hn := (pathMap p).symm.injective.ne hx.ne
  refine lt_of_le_of_ne ?_ hn
  by_contra! h
  apply p.property.2 _ _ h
  change pathMap p ((pathMap p).symm x) ≤ pathMap p ((pathMap p).symm y)
  simpa using hx.le

noncomputable def pathEquiv (n : ℕ) : Tab n ≃ Paths (n*n) (fun _ : Fin n => n) where
  toFun p := ⟨p.val.symm,tab_legal p⟩
  invFun p := ⟨(pathMap p).symm,
    fun b _ _ h => path_order p (Prod.lt_of_lt_of_le h le_rfl),
    fun a _ _ h => path_order p (Prod.lt_of_le_of_lt le_rfl h)⟩
  left_inv p := by
    apply Subtype.ext
    apply Equiv.symm_bijective.injective
    apply Equiv.ext
    intro i
    rfl
  right_inv p := by apply Subtype.ext; rfl

def corner {n : ℕ} (h : Fin n → ℕ) (i : Fin n) : Prop :=
  0<h i ∧ ∀ j, i<j → h j<h i

def decRow {n : ℕ} (h : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  Function.update h i (h i-1)

def tip {n : ℕ} (h : Fin n → ℕ) (hb : ∀ i, h i≤n) (i : Fin n) (hp : 0<h i) : G n :=
  (i,⟨h i-1,by have := hb i; omega⟩)

lemma tip_mem {n : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤n) (i : Fin n) (hc : corner h i) :
    tip h hb i hc.1∈cells h := by change h i-1<h i; have := hc.1; omega

lemma other_cells {n : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤n) (i : Fin n) (hc : corner h i) (x : G n) :
    x∈cells (decRow h i) ↔ x∈cells h ∧ x≠tip h hb i hc.1 := by
  obtain ⟨a,b⟩ := x
  by_cases hx : a=i
  · subst a
    simp [cells,decRow,tip,Fin.ext_iff]; omega
  · simp [cells,decRow,Function.update_of_ne hx,hx,tip]

lemma max_tip {n : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤n) (i : Fin n) (hc : corner h i)
    {x : G n} (hx : x∈cells h) (hle : tip h hb i hc.1≤x) : x=tip h hb i hc.1 := by
  rcases x with ⟨a,b⟩
  have h1 : i≤a := hle.1
  have h2 : h i-1≤b.val := hle.2
  change b.val<h a at hx
  have he : i=a := by
    by_contra hne
    have := hc.2 a (lt_of_le_of_ne h1 hne)
    omega
  apply Prod.ext he.symm
  apply Fin.ext
  change b.val=h i-1
  subst a;omega

lemma last_tip {n k : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤n) (p : Paths (k+1) h) :
    ∃ hc : corner h (p.val (Fin.last k)).1, p.val (Fin.last k)=tip h hb _ hc.1 := by
  let u := p.val (Fin.last k)
  have hu : u∈cells h := p.property.1 ▸ Set.mem_range_self _
  have hv : u.2.val<h u.1 := hu
  have huMax : ∀ x∈cells h, u≤x → x=u := by
    intro x hx hle
    rw [← p.property.1] at hx
    obtain ⟨j,rfl⟩ := hx
    rcases (Fin.le_last j).lt_or_eq with hj|hj
    · exact False.elim (p.property.2 _ _ hj hle)
    · rw [hj]
  have ht : u.2.val=h u.1-1 := by
    let v : G n := (u.1,⟨h u.1-1,by have := hb u.1;omega⟩)
    have he := huMax v (by change h u.1-1<h u.1;omega) ⟨le_rfl,by change u.2.val≤h u.1-1;omega⟩
    exact (congrArg (fun x : G n => x.2.val) he).symm
  have hc : corner h u.1 := by
    refine ⟨by omega,fun j hj => ?_⟩
    by_contra! hle
    have he := huMax (j,u.2) (show u.2.val<h j by omega) ⟨hj.le,le_rfl⟩
    exact hj.ne (congrArg Prod.fst he).symm
  exact ⟨hc,Prod.ext rfl (Fin.ext ht)⟩

lemma crop_ok {n k : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤n) (p : Paths (k+1) h)
    (i : Fin n) (hc : corner h i) (he : p.val (Fin.last k)=tip h hb i hc.1) :
    legal (decRow h i) (fun j : Fin k => p.val j.castSucc) := by
  refine ⟨?_,fun a b hlt => p.property.2 _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)⟩
  ext x
  rw [other_cells hb i hc]
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨p.property.1 ▸ Set.mem_range_self _,?_⟩
    rw [← he]
    exact (path_inj p.property).ne (Fin.castSucc_lt_last j).ne
  · rintro ⟨hx,hne⟩
    rw [← p.property.1] at hx
    obtain ⟨j,rfl⟩ := hx
    induction j using Fin.lastCases with
    | last => exact False.elim (hne he)
    | cast j => exact ⟨j,rfl⟩

lemma grow_ok {n k : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤n) (i : Fin n) (hc : corner h i)
    (p : Paths k (decRow h i)) : legal h (Fin.snoc p.val (tip h hb i hc.1)) := by
  let u := tip h hb i hc.1
  have hmem (j : Fin k) : p.val j∈cells (decRow h i) := p.property.1 ▸ Set.mem_range_self _
  refine ⟨?_,?_⟩
  · ext x
    constructor
    · rintro ⟨j,rfl⟩
      induction j using Fin.lastCases with
      | last => simpa using tip_mem hb i hc
      | cast j => simpa using ((other_cells hb i hc _).mp (hmem j)).1
    · intro hx
      by_cases he : x=u
      · exact ⟨Fin.last k,by simpa [u] using he.symm⟩
      · have hh := (other_cells hb i hc x).mpr ⟨hx,he⟩
        rw [← p.property.1] at hh
        obtain ⟨j,rfl⟩ := hh
        exact ⟨j.castSucc,by simp⟩
  · intro a b hab
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact False.elim (lt_irrefl _ hab)
      | cast j =>
        simp only [Fin.snoc_last,Fin.snoc_castSucc]
        have hh := (other_cells hb i hc _).mp (hmem j)
        exact fun hlo => hh.2 (max_tip hb i hc hh.1 hlo)
    | cast j =>
      induction a using Fin.lastCases with
      | last => exact False.elim ((Fin.le_last _).not_gt hab)
      | cast l => simpa using p.property.2 l j (Fin.castSucc_lt_castSucc_iff.mp hab)

noncomputable def crop {n k : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤n) (p : Paths (k+1) h) :
    (i : {j // corner h j}) × Paths k (decRow h i.val) :=
  ⟨⟨_,(last_tip hb p).choose⟩,⟨_,crop_ok hb p _ (last_tip hb p).choose (last_tip hb p).choose_spec⟩⟩

noncomputable def grow {n k : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤n)
    (p : (i : {j // corner h j}) × Paths k (decRow h i.val)) : Paths (k+1) h :=
  ⟨_,grow_ok hb p.1.val p.1.property p.2⟩

lemma pathHEq {n k : ℕ} {h g : Fin n → ℕ} (he : h=g) {a : Paths k h} {b : Paths k g} (hh : a.val=b.val) : HEq a b := by
  subst g;exact heq_of_eq (Subtype.ext hh)

noncomputable def recurrenceEquiv {n k : ℕ} {h : Fin n → ℕ} (hb : ∀ i, h i≤n) :
    Paths (k+1) h ≃ ((i : {j // corner h j}) × Paths k (decRow h i.val)) where
  toFun := crop hb
  invFun := grow hb
  left_inv p := by
    apply Subtype.ext;funext j
    induction j using Fin.lastCases with
    | last => simpa [grow,crop] using (last_tip hb p).choose_spec.symm
    | cast j => simp [grow,crop]
  right_inv := by
    rintro ⟨⟨i,hi⟩,p⟩
    apply Sigma.ext
    · apply Subtype.ext
      simp [crop,grow,tip]
    · apply pathHEq
      · simp [crop,grow,tip]
      · funext j; simp [crop,grow]

def kernel (x y : ℕ) : ℚ := if y≤x then (Nat.factorial (x-y) : ℚ)⁻¹ else 0

lemma kernel_succ (x y : ℕ) : ((x+1:ℕ)- (y:ℚ))*kernel (x+1) y = kernel x y := by
  by_cases h : y≤x
  · rw [kernel,if_pos (by omega),kernel,if_pos h,show x+1-y=(x-y)+1 by omega,Nat.factorial_succ]
    have he : ((x+1:ℕ):ℚ)-(y:ℚ) = (↑(x-y):ℚ)+1 := by rw [Nat.cast_sub h];push_cast;ring
    rw [he]
    push_cast
    field_simp
  · by_cases he : y=x+1
    · subst y;simp [kernel]
    · simp [kernel,if_neg h,if_neg (show ¬y≤x+1 by omega)]

def posn {n : ℕ} (h : Fin n → ℕ) (i : Fin n) : ℕ := h i + i.rev.val

def mat {n : ℕ} (h : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun r i => kernel (posn h i) r.rev.val

def altered {n : ℕ} (h : Fin n → ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℚ :=
  fun r j => (if j=i then (posn h j:ℚ)-(r.rev.val:ℚ) else 1) * mat h r j

lemma det_rec {n : ℕ} (h : Fin n → ℕ) :
    ∑ i, (altered h i).det = (∑ i, (h i:ℚ))*(mat h).det := by
  classical
  simp only [Matrix.det_apply',altered,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,if_true]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hid : (∑ i, ((posn h i:ℚ)-((s i).rev.val:ℚ)))=∑ i, (h i:ℚ) := by
    simp only [posn,Nat.cast_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    rw [Equiv.sum_comp s (fun i : Fin n => (i.rev.val:ℚ))]
    ring
  rw [← hid,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma det_good {n : ℕ} (h : Fin n → ℕ) (i : Fin n) (hc : corner h i) :
    altered h i = mat (decRow h i) := by
  ext r j
  by_cases he : j=i
  · subst j
    simp only [altered,if_pos rfl,mat,posn,decRow,Function.update_self]
    have hpos := hc.1
    have he : h i+i.rev.val=(h i-1+i.rev.val)+1 := by omega
    rw [he]
    exact kernel_succ _ _
  · simp [altered,mat,posn,decRow,he]

lemma det_bad {n : ℕ} (h : Fin n → ℕ) (hm : Antitone h) (i : Fin n) (hc : ¬corner h i) :
    (altered h i).det=0 := by
  by_cases hj : i.val+1<n
  · let j : Fin n := ⟨i.val+1,hj⟩
    have hij : i<j := by change i.val < i.val+1; omega
    have he : h j=h i := by
      apply le_antisymm (hm hij.le)
      by_contra! hlt
      apply hc
      refine ⟨by omega,fun t ht => (hm ?_).trans_lt hlt⟩
      change i.val+1≤t.val
      exact ht
    have hx : posn h i = posn h j+1 := by
      simp only [posn,he]
      change h i+(n-(i.val+1))=h i+(n-(i.val+1+1))+1
      omega
    apply Matrix.det_zero_of_column_eq hij.ne
    intro r
    simp only [altered,if_pos rfl,if_neg hij.ne.symm,one_mul,mat,hx]
    exact kernel_succ _ _
  · have he : h i=0 := by
      by_contra! hne
      apply hc
      refine ⟨by omega,fun j ht => False.elim ?_⟩
      have := j.isLt
      change i.val<j.val at ht
      omega
    have hx : posn h i=0 := by simp [posn,he,Fin.rev];omega
    apply Matrix.det_eq_zero_of_column_eq_zero i
    intro r
    change (if i=i then (posn h i:ℚ)-r.rev.val else 1)*kernel (posn h i) r.rev.val=0
    rw [if_pos rfl,hx,kernel]
    split <;> rename_i hz
    · have hr : r.rev.val=0 := by omega
      rw [hr];norm_num
    · simp

lemma dec_anti {n : ℕ} {h : Fin n → ℕ} (hm : Antitone h) {i : Fin n} (hc : corner h i) :
    Antitone (decRow h i) := by
  intro a b hab
  by_cases ha : a=i
  · subst a
    by_cases hb : b=i
    · subst b;rfl
    · have := hc.2 b (lt_of_le_of_ne hab (Ne.symm hb))
      simp [decRow,hb];omega
  · by_cases hb : b=i
    · subst b; have := hm hab; simp [decRow,ha];omega
    · simpa [decRow,ha,hb] using hm hab

lemma dec_sum {n : ℕ} {h : Fin n → ℕ} {i : Fin n} (hc : corner h i) :
    (∑ j, decRow h i j)+1 = ∑ j, h j := by
  classical
  rw [← Finset.sum_erase_add univ (decRow h i) (Finset.mem_univ i),
    ← Finset.sum_erase_add univ h (Finset.mem_univ i)]
  have he : (∑ j ∈ univ.erase i, decRow h i j)=∑ j ∈ univ.erase i, h j := by
    exact sum_congr rfl (fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _)
  rw [he]; simp [decRow]; have := hc.1; omega

lemma det_empty (n : ℕ) : (mat (fun _ : Fin n => 0)).det=1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [mat,posn,kernel]
  · intro i j hij
    change kernel (0+j.rev.val) i.rev.val=0
    change i<j at hij
    have ht : j.rev.val < i.rev.val := Fin.rev_lt_rev.mpr hij
    rw [zero_add,kernel,if_neg (not_le.mpr ht)]

lemma count_paths {n k : ℕ} {h : Fin n → ℕ} (hm : Antitone h) (hb : ∀ i, h i≤n) (hs : ∑ i, h i=k) :
    (Nat.card (Paths k h):ℚ)=k.factorial*(mat h).det := by
  classical
  induction k generalizing h with
  | zero =>
    have h0 : h=fun _ => 0 := funext fun i => Finset.sum_eq_zero_iff.mp hs i (mem_univ i)
    subst h
    have hc : Nat.card (Paths 0 (fun _ : Fin n => 0))=1 := by
      apply Nat.card_eq_one_iff_unique.mpr
      refine ⟨inferInstance,⟨⟨Fin.elim0,?_,fun i => i.elim0⟩⟩⟩
      ext x
      simp [cells]
    rw [hc,det_empty];norm_num
  | succ k ih =>
    have he := Nat.card_congr (recurrenceEquiv (k:=k) hb)
    rw [Nat.card_sigma] at he
    rw [he,Nat.cast_sum]
    calc
      _ = ∑ i : {i // corner h i}, (k.factorial:ℚ)*(mat (decRow h i.val)).det := by
        apply sum_congr rfl
        intro i hi
        apply ih (dec_anti hm i.property)
        · intro j
          by_cases he : j=i.val <;> simp [decRow,he,hb]
          exact (hb _).trans (Nat.le_succ _)
        · have := dec_sum i.property;omega
      _ = k.factorial * ∑ i : Fin n, (altered h i).det := by
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [← det_good h _ (Subtype.property _)]
        have hh := Fintype.sum_subtype_add_sum_subtype (corner h) (fun i => (altered h i).det)
        simpa only [show (∑ i : {i // ¬corner h i}, (altered h i.val).det)=0 from
          Finset.sum_eq_zero (fun i _ => det_bad h hm i.val i.property),add_zero] using hh
      _ = _ := by
        rw [det_rec,← Nat.cast_sum,hs,Nat.factorial_succ];push_cast;ring

lemma kernel_fac (x y : ℕ) (hy : y≤x) : (x.factorial:ℚ)*kernel x y = (x.descFactorial y:ℚ) := by
  rw [kernel,if_pos hy]
  have hf := Nat.factorial_mul_descFactorial hy
  have hh : ((x-y).factorial:ℚ) * (x.descFactorial y:ℚ) = x.factorial := by exact_mod_cast hf
  field_simp
  linarith

lemma id_det (n : ℕ) : (Matrix.vandermonde (fun i : Fin n => (i.val:ℚ))).det =
    ∏ k ∈ range n, (k.factorial:ℚ) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Matrix.det_vandermonde_id_eq_superFactorial,Finset.prod_range_succ']
    norm_cast
    simp

lemma square_det (n : ℕ) : (∏ k ∈ range n, ((n+k).factorial:ℚ))*(mat (fun _ : Fin n => n)).det =
    ∏ k ∈ range n, (k.factorial:ℚ) := by
  let A := (mat (fun _ : Fin n => n)).transpose.submatrix Fin.revPerm Fin.revPerm
  have ha : A.det=(mat (fun _ : Fin n => n)).det := by simp [A]
  have elem (i j : Fin n) : A i j = kernel (n+i.val) j.val := by
    change kernel (n+i.rev.rev.val) j.rev.rev.val = _
    rw [Fin.rev_rev,Fin.rev_rev]
  let v := fun i : Fin n => ((n+i.val:ℕ):ℚ)
  let p := fun i : Fin n => descPochhammer ℚ i.val
  have he : Matrix.of (fun i j : Fin n => (((n+i.val).factorial:ℚ)*A i j)) =
      Matrix.of (fun i j : Fin n => (p j).eval (v i)) := by
    ext i j
    simp only [Matrix.of_apply,elem,p,v,descPochhammer_eval_eq_descFactorial]
    exact kernel_fac _ _ (by have := j.isLt; omega)
  have hd := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v p
    (fun i => descPochhammer_natDegree ℚ i.val) (fun i => monic_descPochhammer ℚ i.val)
  rw [← he,Matrix.det_mul_column,ha,Fin.prod_univ_eq_prod_range (fun i => ((n+i).factorial:ℚ))] at hd
  rw [← hd,← id_det]
  have hv : v=fun i : Fin n => (i.val:ℚ)+n := by funext i;dsimp [v];push_cast;ring
  rw [hv,Matrix.det_vandermonde_add]

lemma tab_count (n : ℕ) : Nat.card (Tab n)*(∏ k ∈ range n, (n+k).factorial) =
    (n*n).factorial * ∏ k ∈ range n, k.factorial := by
  have h := count_paths (h:=fun _ : Fin n => n) (k:=n*n) (fun _ _ _ => le_rfl) (fun _ => le_rfl) (by simp)
  rw [← Nat.card_congr (pathEquiv n)] at h
  have hs := square_det n
  have ht : (Nat.card (Tab n):ℚ)*(∏ k ∈ range n, ((n+k).factorial:ℚ)) =
      ((n*n).factorial:ℚ)*∏ k ∈ range n, (k.factorial:ℚ) := by rw [h,← hs];ring
  exact_mod_cast ht

end OMA.Aux079402
open OMA.Aux079402
theorem OMA.solution : type_of% @OMA.S_oeis_a079402.main := by
  intro n
  rw [grid_square,← mul_pow,tab_count]

