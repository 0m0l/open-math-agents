import OMAStatements.S_mo_508342
import Mathlib

open OMA.S_mo_508342

namespace OMA.P_mo_508342

def allowed (a b : Fin 4) : List (BitVec 8) :=
  if a = 0 ∧ b = 3 then [0,128,136,160,168,170,192,204,224,234,238,240,248,250,252,254,255]
  else if a = 0 ∧ b = 2 then [0,170,204,136,238,255]
  else if a = 1 ∧ b = 3 then [0,204,240,192,252,255]
  else if a = 0 ∧ b = 1 then [0,170,255]
  else if a = 1 ∧ b = 2 then [0,204,255]
  else if a = 2 ∧ b = 3 then [0,240,255]
  else [0,255]

set_option maxHeartbeats 2000000 in
lemma mergeTable : ∀ a b c : Fin 4, a ≤ b → b ≤ c →
    ∀ i : Fin (allowed a b).length, ∀ j : Fin (allowed b c).length,
      ((allowed a b).get i &&& (allowed b c).get j) ∈ allowed a c ∧
      ((allowed a b).get i ||| (allowed b c).get j) ∈ allowed a c := by decide

lemma widenTable : ∀ a b c d : Fin 4, a ≤ b → b ≤ c → c ≤ d →
    ∀ i : Fin (allowed b c).length, (allowed b c).get i ∈ allowed a d := by decide

lemma constants : ∀ a : Fin 4, (0 : BitVec 8) ∈ allowed a a ∧
    (255 : BitVec 8) ∈ allowed a a := by decide

def sample (t : Fin 8) : Vertices 3 := fun i => t.val.testBit i.val

def Valid (a : Fin 4) : {n : ℕ} → (Vertices 3 → Vertices n) → Prop
  | 0, _ => True
  | n+1, f => ∃ b : Fin 4, a ≤ b ∧ ∃ v ∈ allowed a b,
      (∀ t : Fin 8, f (sample t) 0 = v.getLsbD t.val) ∧
      Valid b (fun x => Fin.tail (f x))

lemma widen {n : ℕ} {a b : Fin 4} {f : Vertices 3 → Vertices n}
    (hab : a ≤ b) (h : Valid b f) : Valid a f := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨c,hbc,v,hv,he,ht⟩ := h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
    exact ⟨c,hab.trans hbc,_,widenTable a b c c hab hbc le_rfl i,he,ht⟩

lemma valid_gen {m n : ℕ} {g : Vertices m → Vertices n} (hg : Generator g) :
    ∀ (a : Fin 4) (f : Vertices 3 → Vertices m), Valid a f → Valid a (g ∘ f) := by
  induction hg with
  | insert n b =>
    intro a f hf
    cases b
    · exact ⟨a,le_rfl,0,(constants a).1,by intro t; simp [Function.comp_def],by simpa [Function.comp_def] using hf⟩
    · refine ⟨a,le_rfl,255,(constants a).2,?_,by simpa [Function.comp_def] using hf⟩
      have he : ∀ t : Fin 8, (255 : BitVec 8).getLsbD t.val = true := by decide
      intro t
      exact (he t).symm
  | delete n =>
    intro a f hf
    obtain ⟨b,hab,v,hv,he,ht⟩ := hf
    exact widen hab ht
  | meet n =>
    intro a f hf
    obtain ⟨b,hab,v,hv,he,ht⟩ := hf
    obtain ⟨c,hbc,w,hw,he',ht'⟩ := ht
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hw
    refine ⟨c,hab.trans hbc,_,(mergeTable a b c hab hbc i j).1,?_,?_⟩
    · intro t
      have hh := he' t
      change f (sample t) 1 = _ at hh
      simp [Function.comp_def,he t,hh]
    · simpa [Function.comp_def] using ht'
  | join n =>
    intro a f hf
    obtain ⟨b,hab,v,hv,he,ht⟩ := hf
    obtain ⟨c,hbc,w,hw,he',ht'⟩ := ht
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hw
    refine ⟨c,hab.trans hbc,_,(mergeTable a b c hab hbc i j).2,?_,?_⟩
    · intro t
      have hh := he' t
      change f (sample t) 1 = _ at hh
      simp [Function.comp_def,he t,hh]
    · simpa [Function.comp_def] using ht'
  | shift hg ih =>
    intro a f hf
    obtain ⟨b,hab,v,hv,he,ht⟩ := hf
    exact ⟨b,hab,v,hv,by simpa [Function.comp_def] using he,
      by simpa [Function.comp_def] using ih b (fun x => Fin.tail (f x)) ht⟩

lemma valid_id : Valid 0 (id : Vertices 3 → Vertices 3) := by
  refine ⟨1,by decide,170,by decide,?_,2,by decide,204,by decide,?_,3,by decide,240,by decide,?_,trivial⟩ <;> decide

lemma valid_box_aux {n : ℕ} {f : Vertices 3 → Vertices n} (h : IsBoxMap 3 f) : Valid 0 f := by
  induction h with
  | id => exact valid_id
  | push hf hg ih => exact valid_gen hg 0 _ ih

lemma valid_box {n : ℕ} (f : BoxMap 3 n) : Valid 0 f.val := valid_box_aux f.property

lemma headTable {n : ℕ} (f : BoxMap 3 (n+1)) :
    ∃ v ∈ allowed 0 3, ∀ t : Fin 8, f (sample t) 0 = v.getLsbD t.val := by
  obtain ⟨b,hab,v,hv,he,ht⟩ := valid_box f
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
  exact ⟨_,widenTable 0 0 b 3 le_rfl hab (by omega) i,he⟩

def mkGen {m n : ℕ} {f : Vertices m → Vertices n} (h : Generator f) : BoxMap m n :=
  ⟨f,.push .id h⟩

lemma shiftAux {m n : ℕ} {f : Vertices m → Vertices n} (h : IsBoxMap m f) :
    IsBoxMap (m+1) (fun x : Vertices (m+1) => (Fin.cons (x 0) (f (Fin.tail x)) : Vertices (n+1))) := by
  induction h with
  | id => convert (IsBoxMap.id (m := m+1)) using 1; funext x; simp
  | push hf hg ih =>
    convert IsBoxMap.push ih (Generator.shift hg) using 1
    funext x
    simp [Function.comp_def]

def shiftBox {m n : ℕ} (f : BoxMap m n) : BoxMap (m+1) (n+1) :=
  ⟨fun x => Fin.cons (x 0) (f.val (Fin.tail x)), shiftAux f.property⟩

def pt : {n : ℕ} → Vertices n → BoxMap 0 n
  | 0, _ => BoxMap.identity 0
  | n+1, x => (mkGen (.insert n (x 0))).comp (pt (Fin.tail x))

lemma pt_eval {n : ℕ} (x : Vertices n) (e : Vertices 0) : pt x e = x := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    change Fin.cons (x 0) (pt (Fin.tail x) e) = x
    rw [ih, Fin.cons_self_tail]

def slice (n : ℕ) : BoxMap 1 (n+1) := shiftBox (pt (fun _ : Fin n => false))

def vtx (n : ℕ) (b : Bool) : Vertices (n+1) := Fin.cons b (fun _ => false)

lemma slice_eval (n : ℕ) (x : Vertices 1) : slice n x = vtx n (x 0) := by
  change (Fin.cons (x 0) (pt (fun _ : Fin n => false) (Fin.tail x)) : Vertices (n+1)) = _
  rw [pt_eval]
  rfl

def skipMid : BoxMap 3 2 := mkGen (.shift (.delete 1))
def disj : BoxMap 3 1 := (mkGen (.join 0)).comp skipMid
def conj : BoxMap 3 1 := (mkGen (.meet 0)).comp skipMid
def mid : BoxMap 3 1 := (mkGen (m := 2) (n := 1) (.shift (.delete 0))).comp (mkGen (m := 3) (n := 2) (.delete 2))

lemma disj_eval (x : Vertices 3) : disj x 0 = (x 0 || x 2) := by rfl
lemma conj_eval (x : Vertices 3) : conj x 0 = (x 0 && x 2) := by rfl
lemma mid_eval (x : Vertices 3) : mid x 0 = x 1 := by rfl

set_option maxHeartbeats 3000000 in
lemma binaryCheck : ∀ (h : Bool → Bool → Bool),
    (∃ i : Fin (allowed 0 3).length, ∀ t : Fin 8,
      h ((sample t 0) || (sample t 2)) (sample t 1) = ((allowed 0 3).get i).getLsbD t.val) →
    (∃ i : Fin (allowed 0 3).length, ∀ t : Fin 8,
      h ((sample t 0) && (sample t 2)) (sample t 1) = ((allowed 0 3).get i).getLsbD t.val) →
    ((∀ b : Bool, h b false = b) ↔ (∀ b : Bool, h b true = b)) := by decide

def preserves {n : ℕ} (f : BoxMap (n+1) (n+1)) : Prop :=
  ∀ b : Bool, f (vtx n b) 0 = b

lemma hom_preserves {n : ℕ} {f g : BoxMap (n+1) (n+1)} (hfg : ProductHomotopy f g) :
    preserves f ↔ preserves g := by
  obtain ⟨H,hf,hg⟩ := hfg
  let e : Vertices 0 := fun i => Fin.elim0 i
  let h : Bool → Bool → Bool := fun b t => H.app 0 (pt (vtx n b)) (BoxMap.point t) e 0
  have natural (u : BoxMap 3 1) (x : Vertices 3) :
      H.app 3 ((slice n).comp u) mid x 0 = h (u x 0) (mid x 0) := by
    have eq := congrArg (fun (v : BoxMap 0 (n+1)) => v e 0)
      (H.naturality ((slice n).comp u) mid (pt x))
    have hu : ((slice n).comp u).comp (pt x) = pt (vtx n (u x 0)) := by
      apply Subtype.ext
      funext y
      change slice n (u (pt x y)) = pt (vtx n (u x 0)) y
      rw [pt_eval,pt_eval,slice_eval]
    have hm : mid.comp (pt x) = BoxMap.point (mid x 0) := by
      apply Subtype.ext
      funext y i
      have : i = 0 := Subsingleton.elim _ _
      subst i
      change mid (pt x y) 0 = (Fin.cons (mid x 0) y : Vertices 1) 0
      rw [pt_eval,Fin.cons_zero]
    rw [hu,hm] at eq
    change H.app 3 ((slice n).comp u) mid (pt x e) 0 = _ at eq
    rwa [pt_eval] at eq
  have hd := headTable (H.app 3 ((slice n).comp disj) mid)
  have hc := headTable (H.app 3 ((slice n).comp conj) mid)
  obtain ⟨v,hv,hev⟩ := hd
  obtain ⟨w,hw,hew⟩ := hc
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hw
  have hb := binaryCheck h ⟨i,by intro t; simpa [natural,disj_eval,mid_eval] using hev t⟩
    ⟨j,by intro t; simpa [natural,conj_eval,mid_eval] using hew t⟩
  have endpoint (b t : Bool) : h b t = (if t then g else f) (vtx n b) 0 := by
    have he : (BoxMap.point t).comp (BoxMap.toPoint 0) = BoxMap.point t := by
      apply Subtype.ext
      funext x
      rfl
    cases t
    · have eq := congrArg (fun (v : BoxMap 0 (n+1)) => v e 0) (hf 0 (pt (vtx n b)))
      rw [he] at eq
      change h b false = f (pt (vtx n b) e) 0 at eq
      simpa [pt_eval] using eq
    · have eq := congrArg (fun (v : BoxMap 0 (n+1)) => v e 0) (hg 0 (pt (vtx n b)))
      rw [he] at eq
      change h b true = g (pt (vtx n b) e) 0 at eq
      simpa [pt_eval] using eq
  simpa [endpoint,preserves] using hb

lemma eqv_preserves {n : ℕ} {f g : BoxMap (n+1) (n+1)}
    (h : Relation.EqvGen (@ProductHomotopy (n+1)) f g) :
    preserves f ↔ preserves g := by
  induction h with
  | rel a b h => exact hom_preserves h
  | refl a => rfl
  | symm a b h ih => exact ih.symm
  | trans a b c h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

end OMA.P_mo_508342

open OMA.P_mo_508342

theorem OMA.solution : type_of% @OMA.S_mo_508342.main := by
  intro n
  cases n with
  | zero =>
    simp only [eq_self_iff_true,iff_true]
    refine ⟨BoxMap.identity 0,?_⟩
    have he : BoxMap.constant (BoxMap.identity 0) = BoxMap.identity 0 := by
      apply Subtype.ext
      funext x i
      exact Fin.elim0 i
    rw [he]
    exact Relation.EqvGen.refl _
  | succ n =>
    constructor
    · rintro ⟨p,hp⟩
      have hh := eqv_preserves hp
      have h := hh.mp (by intro b; rfl)
      have h0 := h false
      have h1 := h true
      have he : BoxMap.toPoint (n+1) (vtx n false) = BoxMap.toPoint (n+1) (vtx n true) := by
        funext i
        exact Fin.elim0 i
      change p (BoxMap.toPoint (n+1) (vtx n false)) 0 = false at h0
      change p (BoxMap.toPoint (n+1) (vtx n true)) 0 = true at h1
      rw [he,h1] at h0
      contradiction
    · omega
