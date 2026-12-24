import OMAStatements.S_mo_381668
import Mathlib
open OMA.S_mo_381668 Module
namespace Grass
noncomputable section
variable {k I : Type} [Field k] {q : ℕ}

def vs (s : Simplex q) := Finset.univ.image s.verts

lemma mono (s : Simplex q) : StrictMono s.verts := fun _ _ h => s.strictMono _ _ h

lemma size (s : Simplex q) : (vs s).card = q+1 := by
  simp [vs, Finset.card_image_of_injective _ (mono s).injective]

lemma mem (s : Simplex q) (a) : a ∈ vs s ↔ s.hasVert a := by
  simp [vs, Simplex.hasVert]

lemma extS {s t : Simplex q} (h : vs s = vs t) : s = t := by
  have E (u : Simplex q) (e : vs u = vs t) :
      u.verts = (vs t).orderEmbOfFin (size t) := by
    apply Finset.orderEmbOfFin_unique _ _ (mono u)
    intro i
    rw [← e]
    exact (mem _ _).mpr ⟨i,rfl⟩
  have e := (E s h).trans (E t rfl).symm
  cases s; cases t; congr

instance : Finite (Simplex q) := Finite.of_injective vs fun _ _ => extS

lemma del (s : Simplex (q+1)) (j : Fin (q+2)) :
    vs (s.face j) = (vs s).erase (s.verts j) := by
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨i,rfl⟩ := (mem _ _).mp ha
    apply Finset.mem_erase.mpr
    unfold Simplex.face
    simp only
    split <;> exact ⟨(mono s).injective.ne (by simp only [ne_eq, Fin.ext_iff]; omega), (mem _ _).mpr ⟨_,rfl⟩⟩
  · rw [size, Finset.card_erase_of_mem ((mem _ _).mpr ⟨j,rfl⟩),size]; omega

lemma ins (s : Simplex q) (a) (ha : a ∉ vs s) :
    ∃ (t : Simplex (q+1)) (j : Fin (q+2)), t.verts j = a ∧ t.face j = s := by
  have h : (insert a (vs s)).card = q+2 := by rw [Finset.card_insert_of_notMem ha,size]
  let t : Simplex (q+1) := ⟨_, fun _ _ h' => ((insert a (vs s)).orderEmbOfFin h).strictMono h'⟩
  have e : vs t = insert a (vs s) := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨i,rfl⟩ := (mem _ _).mp hb
      exact Finset.orderEmbOfFin_mem _ _ _
    · rw [size,h]
  obtain ⟨j,hj⟩ := (mem t a).mp (by simp [e])
  exact ⟨t,j,hj,extS (by rw [del,e,hj,Finset.erase_insert ha])⟩

abbrev V (I k : Type) := I → Exp6 → k
abbrev C (I k : Type) (q : ℕ) := Simplex q → V I k

def alt {E : Type} [AddCommGroup E] : {n : ℕ} → (Fin n → E) → E
  | 0, _ => 0
  | _+1,f => f 0 - alt (fun i => f i.succ)

lemma double {E : Type} [AddCommGroup E] {n : ℕ}
    (f : Fin (n+1) → Fin n → E)
    (h : ∀ i j : Fin n, i ≤ j → f i.castSucc j = f j.succ i) :
    alt (fun i => alt (f i)) = 0 := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    have sub (a b : Fin (n+1) → E) :
        alt (fun i => a i - b i) = alt a - alt b := by
      clear h f ih
      generalize n+1 = m at *
      induction m with
      | zero => simp [alt]
      | succ m ih => rw [alt,alt,alt, ih]; abel
    have e : f 0 = fun i => f i.succ 0 := funext fun i => h 0 i (Fin.zero_le _)
    rw [alt, e]
    change _ - alt (fun i => f i.succ 0 - alt (fun j => f i.succ j.succ)) = _
    rw [sub, ih (fun i j => f i.succ j.succ) (fun i j hij => h i.succ j.succ (Fin.succ_le_succ_iff.mpr hij))]
    simp

lemma scalarAlt {n : ℕ} (f : Fin n → V I k) (r : I) (a : Exp6) :
    alt f r a = altSum (fun i => f i r a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [alt,altSum,ih]

lemma aMap {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module k E] [Module k F]
    (T : E →ₗ[k] F) {n : ℕ} (f : Fin n → E) : T (alt f) = alt (fun i => T (f i)) := by
  induction n with
  | zero => simp [alt]
  | succ n ih => rw [alt,map_sub,ih,alt]

def D : C I k q →ₗ[k] C I k (q+1) where
  toFun c s := alt (fun j => c (s.face j))
  map_add' c b := by
    funext s
    have H {n} (f g : Fin n → V I k) : alt (fun i => f i + g i) = alt f + alt g := by
      induction n with
      | zero => simp [alt]
      | succ n ih => rw [alt,alt,alt,ih]; abel
    exact H (fun j => c (s.face j)) (fun j => b (s.face j))
  map_smul' a c := by
    funext s
    exact (aMap (a • LinearMap.id (R := k)) (fun j => c (s.face j))).symm

lemma DD (c : C I k q) : D (D c) = 0 := by
  funext s
  apply double (fun i j => c ((s.face i).face j))
  intro i j h
  congr 1
  apply extS
  rw [del,del,del,del]
  have h₁ : (s.face i.castSucc).verts j = s.verts j.succ := by
    simp only [Simplex.face, Fin.val_castSucc, if_neg (show ¬j.val < i.val by omega)]; rfl
  have h₂ : (s.face j.succ).verts i = s.verts i.castSucc := by
    simp only [Simplex.face, Fin.val_succ, if_pos (show i.val < j.val+1 by omega)]; rfl
  rw [h₁,h₂,Finset.erase_right_comm]

def P (k I : Type) [Field k] (d : ℤ) (u : Fin 6 → Prop) : Submodule k (V I k) where
  carrier := {x | ∀ r, (Function.support (x r)).Finite ∧ ∀ a, x r a ≠ 0 →
    expDeg a = d ∧ ∀ i, a i < 0 → u i}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy r
    refine ⟨((hx r).1.union (hy r).1).subset (Function.support_add _ _),fun a h => ?_⟩
    by_cases e : x r a = 0
    · exact (hy r).2 a (by simpa [e] using h)
    exact (hx r).2 a e
  smul_mem' := by
    intro b x hx r
    have H (a) (h : (b • x) r a ≠ 0) : x r a ≠ 0 := fun e => h (by simp [e])
    exact ⟨(hx r).1.subset (fun {a} => H a), fun a h => (hx r).2 a (H a h)⟩

abbrev U (k I : Type) [Field k] (d : ℤ) (s : Simplex q) := P k I d s.hasVert
abbrev G (k I : Type) [Field k] (d : ℤ) := P k I d fun _ => False
abbrev W (k I : Type) [Field k] (d : ℤ) := P k I d fun _ => True

variable {d e : ℤ}
lemma op {s : Simplex q} {x : V I k} :
    x ∈ U k I d s ↔ ∀ r, IsOP5 k d s (x r) := by
  classical
  constructor
  · intro h r
    have F := (h r).1
    exact ⟨⟨F.toFinset.toList,fun a ha => Finset.mem_toList.mpr (F.mem_toFinset.mpr ha)⟩,
      fun a ha => ((h r).2 a ha).1,fun a ha => ((h r).2 a ha).2⟩
  · intro h r
    obtain ⟨⟨l,hl⟩,h₁,h₂⟩ := h r
    exact ⟨(l.finite_toSet).subset (fun {a} => hl a), fun a ha => ⟨h₁ a ha,h₂ a ha⟩⟩

lemma widen {u v : Fin 6 → Prop} (h : ∀ i, u i → v i) : P k I d u ≤ P k I d v :=
  fun _ hx r => ⟨(hx r).1,fun a ha => ⟨((hx r).2 a ha).1,
    fun i hi => h i (((hx r).2 a ha).2 i hi)⟩⟩

def A (k I : Type) [Field k] (d : ℤ) (q : ℕ) : Submodule k (C I k q) :=
  Submodule.pi Set.univ (fun s => U k I d s)

lemma reg {x : C I k q} : x ∈ A k I d q ↔ ∀ s, x s ∈ U k I d s :=
  ⟨fun h s => h s (Set.mem_univ _),fun h s _ => h s⟩

lemma dreg {x : C I k q} (h : x ∈ A k I d q) : D x ∈ A k I d (q+1) := by
  apply reg.mpr
  intro s
  have H {n} (f : Fin n → V I k) (hf : ∀ j, f j ∈ U k I d s) : alt f ∈ U k I d s := by
    induction n with
    | zero => exact Submodule.zero_mem _
    | succ n ih => exact Submodule.sub_mem _ (hf 0) (ih _ fun j => hf j.succ)
  apply H (fun j => x (s.face j))
  intro j
  apply widen _ (reg.mp h _)
  intro i hi
  rw [← mem,del] at hi
  exact (mem _ _).mp (Finset.mem_erase.mp hi).2

lemma single {n : ℕ} (f : Fin n → k) (j : Fin n) (h : ∀ i, i ≠ j → f i = 0) :
    altSum f = (-1)^j.val * f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [altSum]
    cases j using Fin.cases with
    | zero =>
      have E : (fun i : Fin n => f i.succ) = fun _ => 0 :=
        funext fun i => h _ (Fin.succ_ne_zero i)
      have Z (m : ℕ) : altSum (fun _ : Fin m => (0:k)) = 0 := by
        induction m <;> simp_all only [altSum, sub_zero]
      rw [E,Z]; simp
    | succ j =>
      rw [h 0 (Ne.symm (Fin.succ_ne_zero j)), ih _ j (fun i hi => h _ (by simpa using hi))]
      simp [pow_succ]

def topS : Simplex 5 := ⟨id,fun _ _ h => h⟩

lemma full (s : Simplex q) (h : ∀ a, s.hasVert a) : q = 5 := by
  have e : vs s = Finset.univ := Finset.eq_univ_of_forall fun a => (mem _ _).mpr (h a)
  have := size s
  rw [e,Finset.card_univ,Fintype.card_fin] at this
  omega

lemma uniq (s : Simplex 5) : s = topS := by
  apply extS
  have H (u : Simplex 5) : vs u = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [size]; rfl)
  rw [H,H]

abbrev neg (a : Exp6) := ∀ i, a i < 0

def cut : V I k →ₗ[k] V I k where
  toFun x r a := if neg a then x r a else 0
  map_add' := by intros; funext r a; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' := by intros; funext r a; simp only [Pi.smul_apply,RingHom.id_apply]; split_ifs <;> simp

lemma exactP {x : C I k (q+1)} (hx : x ∈ A k I d (q+1)) (hd : D x = 0)
    (ht : ∀ s, cut (x s) = 0) : ∃ b ∈ A k I d q, D b = x := by
  classical
  let v (a : Exp6) := if h : ¬neg a then Classical.choose (not_forall.mp h) else 0
  have hv (a) (ha : ¬neg a) : ¬a (v a) < 0 := by
    simp only [v,dif_pos ha]
    exact Classical.choose_spec (not_forall.mp ha)
  have ex (s : Simplex q) (a : Exp6) :
      ∃ z : V I k, ∀ r,
        (v a ∈ vs s ∨ neg a → z r a = 0) ∧
        ∀ (t : Simplex (q+1)) (j : Fin (q+2)), t.verts j = v a → t.face j = s →
          z r a = (-1)^j.val * x t r a := by
    by_cases h : v a ∈ vs s
    · refine ⟨0,fun r => ⟨fun _ => rfl,fun t j hj he => ?_⟩⟩
      rw [← he,del,hj] at h
      simp at h
    obtain ⟨u,i,hi,hu⟩ := ins s _ h
    refine ⟨(-1:k)^i.val • x u,fun r => ⟨fun hn => ?_,fun t j hj he => ?_⟩⟩
    · have E := congrFun (congrFun (ht u) r) a
      simp only [cut,LinearMap.coe_mk,AddHom.coe_mk,if_pos (hn.resolve_left h)] at E
      simp [E]
    · have E (w : Simplex (q+1)) l (hl : w.verts l = v a) (hw : w.face l = s) :
          vs w = insert (v a) (vs s) := by
        rw [← hw,del,← hl,Finset.insert_erase ((mem _ _).mpr ⟨l,rfl⟩)]
      have et := extS ((E t j hj he).trans (E u i hi hu).symm)
      subst t
      rw [(mono u).injective (hj.trans hi.symm)]
      rfl
  choose z hz using ex
  let b : C I k q := fun s r a => z s a r a
  have supportB (s r a) (h : b s r a ≠ 0) :
      ∃ t, x t r a ≠ 0 ∧ vs t = insert (v a) (vs s) ∧ ¬neg a := by
    have H := mt (hz s a r).1 h
    obtain ⟨t,j,hj,he⟩ := ins s _ (not_or.mp H).1
    refine ⟨t, fun e => h (by simp [b,(hz s a r).2 t j hj he,e]),?_,(not_or.mp H).2⟩
    rw [← he,del,← hj,Finset.insert_erase ((mem _ _).mpr ⟨j,rfl⟩)]
  have hb : b ∈ A k I d q := by
    apply reg.mpr
    intro s r
    refine ⟨(Set.finite_iUnion (fun t => (reg.mp hx t r).1)).subset ?_,fun a ha => ?_⟩
    · intro a ha
      obtain ⟨t,h,_⟩ := supportB s r a ha
      exact Set.mem_iUnion.mpr ⟨t,h⟩
    obtain ⟨t,h,e,hn⟩ := supportB s r a ha
    obtain ⟨h₁,h₂⟩ := (reg.mp hx t r).2 a h
    refine ⟨h₁, fun i hi => ?_⟩
    have H := (mem _ _).mpr (h₂ i hi)
    rw [e,Finset.mem_insert] at H
    exact (mem _ _).mp (H.resolve_left (by rintro rfl; exact hv a hn hi))
  refine ⟨b,hb,?_⟩
  have onV (t : Simplex (q+1)) r a (h : v a ∈ vs t) : D b t r a = x t r a := by
    obtain ⟨j,hj⟩ := (mem _ _).mp h
    change alt (fun i => b (t.face i)) r a = _
    rw [scalarAlt,single _ j]
    · dsimp [b]
      rw [(hz _ a r).2 t j hj rfl,← mul_assoc,← mul_pow]
      simp
    · intro i hi
      apply (hz _ a r).1
      left
      rw [del,← hj]
      exact Finset.mem_erase.mpr ⟨(mono t).injective.ne (Ne.symm hi),(mem _ _).mpr ⟨_,rfl⟩⟩
  funext s r a
  by_cases h : v a ∈ vs s
  · exact onV s r a h
  obtain ⟨t,j,hj,he⟩ := ins s _ h
  have H := congrFun (congrFun (congrFun
    (show D (D b - x) = 0 by rw [map_sub,DD,hd,sub_zero]) t) r) a
  change alt (fun i => (D b - x) (t.face i)) r a = 0 at H
  rw [scalarAlt,single _ j] at H
  · simpa [he,sub_eq_zero] using H
  · intro i hi
    apply sub_eq_zero.mpr
    apply onV
    rw [del,← hj]
    exact Finset.mem_erase.mpr ⟨(mono t).injective.ne (Ne.symm hi),(mem _ _).mpr ⟨_,rfl⟩⟩

lemma small {s : Simplex q} {x : V I k} (h : x ∈ U k I d s) (hq : q ≠ 5) : cut x = 0 := by
  funext r a
  change (if neg a then x r a else 0) = 0
  split
  next ha => exact by_contradiction fun e => hq (full s fun i => ((h r).2 a e).2 i (ha i))
  rfl

lemma cutD {x : C I k 4} (h : x ∈ A k I d 4) : cut (D x topS) = 0 := by
  change cut (alt (fun i => x (topS.face i))) = 0
  rw [aMap]
  simp only [fun i => small (reg.mp h (topS.face i)) (by decide),alt,sub_zero]

lemma constP {x : C I k 0} (hx : x ∈ A k I d 0) (hd : D x = 0) :
    ∃ z ∈ G k I d, x = fun _ => z := by
  let pt (i : Fin 6) : Simplex 0 := ⟨fun _ => i,fun a b h => by omega⟩
  have E (s : Simplex 0) : x s = x (pt 0) := by
    by_cases h : 0 ∈ vs s
    · obtain ⟨i,hi⟩ := (mem _ _).mp h
      have es : s = pt 0 := by
        apply extS
        have e : s.verts = fun _ => 0 := funext fun j => (congrArg s.verts (show j = i by omega)).trans hi
        simp [vs,e,pt]
      rw [es]
    obtain ⟨t,j,hj,he⟩ := ins s _ h
    have H := congrFun hd t
    change x (t.face 0) - (x (t.face 1) - 0) = 0 at H
    rw [sub_zero,sub_eq_zero] at H
    have et : t.face 1 = pt 0 := by
      apply extS
      have ej : j = 0 := by
        by_contra hn
        have := t.strictMono 0 j (by fin_cases j <;> simp_all)
        rw [hj] at this
        exact Nat.not_lt_zero _ this
      subst j
      have e : (t.face 1).verts = fun _ => 0 := by
        funext i
        fin_cases i
        exact hj
      simp [vs,e,pt]
    rw [← he,← et]
    fin_cases j <;> first | exact H | rfl
  refine ⟨x (pt 0),?_,funext E⟩
  intro r
  refine ⟨(reg.mp hx _ r).1,fun a ha => ⟨((reg.mp hx _ r).2 a ha).1,fun i hi => ?_⟩⟩
  have F (j) : j = i := by
    have m := reg.mp hx (pt j) r
    rw [E] at m
    exact (((m.2 a ha).2 i hi).choose_spec)
  exact absurd ((F 0).trans (F 1).symm) (by decide)

def Q : V I k →ₗ[k] V I k where
  toFun x r := mulQ (x r)
  map_add' := by intros; funext r a; simp [mulQ]; abel
  map_smul' := by intros; funext r a; simp [mulQ,mul_add,mul_sub]

def up (a : Exp6) : Exp6 := fun i => a i + (if i = 0 then 1 else 0) + (if i = 5 then 1 else 0)

lemma cancel (a : Exp6) : expShift 0 5 (up a) = a := by
  funext i; simp only [up,expShift]; omega

lemma injQ {x : V I k} (hx : x ∈ W k I d) (h : Q x = 0) : x = 0 := by
  funext r a
  by_contra hn
  obtain ⟨b,hb,hm⟩ := (hx r).1.exists_maximalFor (fun a : Exp6 => a 0) _ ⟨a,hn⟩
  have F (c : Exp6) (hc : b 0 < c 0) : x r c = 0 := by
    by_contra ne
    exact hc.not_ge (hm (show c ∈ Function.support (x r) from ne) hc.le)
  have E := congrFun (congrFun h r) (up b)
  change mulQ (x r) (up b) = 0 at E
  rw [mulQ,cancel,F (expShift 1 4 _) (by simp [expShift,up]),F (expShift 2 3 _) (by simp [expShift,up]),
    sub_zero,add_zero] at E
  exact hb E

variable {u : Fin 6 → Prop}
lemma shift {x : V I k} (h : x ∈ P k I d u) (i : Fin 6) (r : I) :
    (fun _ : I => mulP i (x r)) ∈ P k I (d+1) u := by
  intro l
  have H : Function.Injective (expShift1 i) := by
    intro a b e
    funext j
    have := congrFun e j
    simpa [expShift1] using this
  refine ⟨(h r).1.preimage H.injOn,fun a ha => ?_⟩
  obtain ⟨he,hp⟩ := (h r).2 (expShift1 i a) ha
  refine ⟨?_,fun j hj => hp j (by unfold expShift1; split <;> omega)⟩
  unfold expDeg
  fin_cases i <;> simp [expDeg,expShift1] at he <;> omega

lemma qreg {x : V I k} (h : x ∈ P k I d u) (he : e = d+2) :
    Q x ∈ P k I e u := by
  subst e
  intro r
  have F (i j) : (fun _ : I => fun a => x r (expShift i j a)) ∈ P k I (d+2) u := by
    rw [show d+2 = d+1+1 by omega]
    exact shift (shift h j r) i r
  exact (Submodule.add_mem _ (Submodule.sub_mem _ (F 0 5) (F 1 4)) (F 2 3)) r

lemma cutW {x : V I k} (h : x ∈ W k I d) : cut x ∈ W k I d := by
  intro r
  have E (a) (ha : cut x r a ≠ 0) : x r a ≠ 0 := by
    change (if neg a then _ else _) ≠ _ at ha
    split at ha <;> simp_all
  exact ⟨(h r).1.subset (fun {a} => E a),fun a ha => (h r).2 a (E a ha)⟩

lemma surQ (x : V I k) (hx : x ∈ W k I d) :
    ∃ y ∈ W k I (d-2), cut (x - Q y) = 0 := by
  suffices H : ∀ n : ℕ, ∀ x ∈ W k I d, (∀ r a, x r a ≠ 0 → neg a → -a 1 - a 2 ≤ (n:ℤ)) →
      ∃ y ∈ W k I (d-2), cut (x - Q y) = 0 by
    refine H (-d).toNat x hx fun r a ha h => ?_
    have e := ((hx r).2 a ha).1
    unfold expDeg at e
    have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
    omega
  intro n
  induction n with
  | zero =>
    intro x hx h
    refine ⟨0,Submodule.zero_mem _,?_⟩
    rw [map_zero,sub_zero]
    funext r a
    change (if neg a then x r a else 0) = 0
    split
    next ha => by_contra hn; have := h r a hn ha; have := ha 1; have := ha 2; omega
    rfl
  | succ n ih =>
    intro x hx h
    let y : V I k := fun r a => cut x r (up a)
    have hy : y ∈ W k I (d-2) := by
      intro r
      refine ⟨(cutW hx r).1.preimage (Function.LeftInverse.injective cancel).injOn,
        fun a ha => ⟨?_,fun _ _ => trivial⟩⟩
      have E := ((cutW hx r).2 (up a) ha).1
      simp [expDeg,up] at E
      unfold expDeg; omega
    have hQ : Q y ∈ W k I d := by
      apply qreg hy (by omega)
    obtain ⟨z,hz,he⟩ := ih (x - Q y) (Submodule.sub_mem _ hx hQ) (by
      intro r a ha hn
      by_contra! hlt
      have F (i j : Fin 6) (hi : i = 1 ∨ i = 2) :
          y r (expShift i j a) = 0 := by
        by_contra ne
        change (if neg (up (expShift i j a)) then x r _ else 0) ≠ 0 at ne
        split at ne
        case isFalse => contradiction
        next hn' =>
          have H := h r (up (expShift i j a)) ne hn'
          rcases hi with rfl|rfl <;> simp [up,expShift] at H <;> split_ifs at H <;> omega
      have e : up (expShift 0 5 a) = a := by funext l; simp only [up,expShift]; omega
      apply ha
      change x r a - mulQ (y r) a = 0
      rw [mulQ,F 1 4 (by decide),
        F 2 3 (by decide)]
      simp [y,e,cut]; split_ifs <;> simp_all)
    exact ⟨y+z,Submodule.add_mem _ hy hz,by rw [map_add,← sub_sub]; exact he⟩

abbrev pos (a : Exp6) := ∀ i, 0 ≤ a i
abbrev Mon (d : ℤ) := {a : Exp6 // expDeg a = d ∧ pos a}
def num (d : ℤ) := (d+5).toNat.choose 5

lemma count (d : ℤ) : Finite (Mon d) ∧ Nat.card (Mon d) = num d := by
  by_cases hd : d < 0
  · have : IsEmpty (Mon d) := ⟨fun ⟨a,e,h⟩ => by
      unfold expDeg at e
      have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
      omega⟩
    exact ⟨inferInstance, by rw [num,Nat.choose_eq_zero_of_lt (by omega)]; simp⟩
  let E : Mon d ≃ {a : Fin 6 → ℕ // ∑ i, a i = d.toNat} :=
    { toFun := fun b => ⟨fun i => (b.val i).toNat,by
        rcases b with ⟨a,e,h⟩
        simp [Fin.sum_univ_succ]
        unfold expDeg at e
        have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5
        omega⟩
      invFun := fun ⟨a,h⟩ => ⟨fun i => a i, by
        simp [Fin.sum_univ_succ] at h
        exact ⟨by simp only [expDeg]; omega,fun i => by simp⟩⟩
      left_inv := fun a => Subtype.ext (funext fun i => Int.toNat_of_nonneg (a.prop.2 i))
      right_inv := fun a => by cases a; apply Subtype.ext; funext i; exact Int.toNat_natCast _ }
  let F := E.trans (Sym.equivNatSumOfFintype (Fin 6) d.toNat).symm
  refine ⟨Finite.of_equiv _ F.symm,?_⟩
  rw [Nat.card_congr F,Nat.card_eq_fintype_card,Sym.card_sym_eq_choose,Fintype.card_fin,
    ← Nat.choose_symm (show d.toNat ≤ 6 + d.toNat - 1 by omega),num]
  congr 1 <;> omega

def N (k I : Type) [Field k] (d : ℤ) := W k I d ⊓ LinearMap.ker (cut - LinearMap.id)
lemma nmem {x : V I k} : x ∈ N k I d ↔ x ∈ W k I d ∧ cut x = x := by
  simp [N,sub_eq_zero]

lemma cutN {x : V I k} (h : x ∈ W k I d) : cut x ∈ N k I d := by
  refine nmem.mpr ⟨cutW h,?_⟩
  funext r a
  simp only [cut,LinearMap.coe_mk,AddHom.coe_mk]; split_ifs <;> rfl

section
variable [Fintype I]

lemma block (S : Submodule k (V I k)) (m : ℤ) (f : Mon m → Exp6) (hf : Function.Injective f)
    (hs : ∀ x, x ∈ S ↔ ∀ r, Function.support (x r) ⊆ Set.range f) :
    FiniteDimensional k S ∧ finrank k S = Fintype.card I * num m := by
  have := (count m).1
  let := Fintype.ofFinite (Mon m)
  let L : S →ₗ[k] (I → Mon m → k) :=
    { toFun := fun x r a => x.val r (f a)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have bij : Function.Bijective L := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      apply Subtype.ext
      funext r a
      by_contra hn
      obtain ⟨b,rfl⟩ := (hs _).mp x.prop r hn
      exact hn (congrFun (congrFun hx r) b)
    intro y
    classical
    let x := fun r => Function.extend f (y r) (fun _ => 0)
    have H : x ∈ S := by
      rw [hs]
      intro r a ha
      by_contra hn
      exact ha (Function.extend_apply' _ _ _ (by exact hn))
    exact ⟨⟨x,H⟩,funext fun r => funext fun a => hf.extend_apply (y r) (fun _ => 0) a⟩
  let E := LinearEquiv.ofBijective L bij
  refine ⟨Module.Finite.of_injective L bij.1,?_⟩
  rw [E.finrank_eq,finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    finrank_pi,← (count m).2,Nat.card_eq_fintype_card]

lemma gd (d : ℤ) : FiniteDimensional k (G k I d) ∧
    finrank k (G k I d) = Fintype.card I * num d := by
  have := (count d).1
  apply block _ _ Subtype.val Subtype.val_injective
  intro x
  exact ⟨fun h r a ha => ⟨⟨a,((h r).2 a ha).1,fun i => le_of_not_gt (((h r).2 a ha).2 i)⟩,rfl⟩,
    fun h r => ⟨(Set.finite_range _).subset (h r),fun a ha => by
      obtain ⟨b,rfl⟩ := h r ha
      exact ⟨b.prop.1,fun i => (b.prop.2 i).not_gt⟩⟩⟩

lemma nd (d : ℤ) : FiniteDimensional k (N k I d) ∧
    finrank k (N k I d) = Fintype.card I * num (-d-6) := by
  have := (count (-d-6)).1
  let f (a : Exp6) : Exp6 := fun i => -a i - 1
  have F : Function.Involutive f := fun a => by funext i; simp [f]
  have J (a) : expDeg (f a) = -expDeg a - 6 := by simp [expDeg,f]; ring
  apply block _ _ (fun a => f a.val) (F.injective.comp Subtype.val_injective)
  intro x
  rw [nmem]
  constructor
  · rintro ⟨h,e⟩ r a ha
    have H : neg a := by
      by_contra hn
      exact ha (by rw [← e]; exact if_neg hn)
    refine ⟨⟨f a,?_,fun i => by have := H i; unfold f; omega⟩,F a⟩
    rw [J,((h r).2 a ha).1]
  intro h
  constructor
  · intro r
    refine ⟨(Set.finite_range _).subset (h r),fun a ha => ?_⟩
    obtain ⟨b,rfl⟩ := h r ha
    exact ⟨by rw [J,b.prop.1]; ring,fun _ _ => trivial⟩
  funext r a
  by_cases H : neg a
  · exact if_pos H
  rw [show cut x r a = 0 from if_neg H]
  symm
  by_contra hn
  obtain ⟨b,rfl⟩ := h r hn
  exact H fun i => by have := b.prop.2 i; simp only [f]; omega

end

def Has {X : Type} [AddCommGroup X] (k : Type) [Field k] [Module k X]
    (Z B : X → Prop) (n : ℕ) :=
  ∃ v : Fin n → X, (∀ i, Z (v i)) ∧
    (∀ a : Fin n → k, B (∑ i, a i • v i) → ∀ i, a i = 0) ∧
    ∀ x, Z x → ∃ a : Fin n → k, B (x - ∑ i, a i • v i)

structure Res (k I : Type) [Field k] (e d : ℤ) where
  R : V I k →ₗ[k] V I k
  L : V I k →ₗ[k] V I k
  rl : ∀ x, R (L x) = Q x
  lr : ∀ x, L (R x) = Q x
  rr : ∀ {u x}, x ∈ P k I e u → R x ∈ P k I d u
  ll : ∀ {u x}, x ∈ P k I (d-2) u → L x ∈ P k I e u
  cr : ∀ x, cut (R (cut x)) = cut (R x)

variable (T : Res k I e d)
def act (R : V I k →ₗ[k] V I k) : C I k q →ₗ[k] C I k q where
  toFun x s := R (x s)
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

lemma comm (R : V I k →ₗ[k] V I k) (x : C I k q) :
    D (act R x) = act R (D x) := funext fun s => (aMap R (fun j => x (s.face j))).symm

lemma iR {x y : C I k q} (hx : x ∈ A k I e q) (hy : y ∈ A k I e q)
    (h : act T.R x = act T.R y) : x = y := by
  funext s
  apply sub_eq_zero.mp
  apply injQ (widen (fun _ _ => trivial) (Submodule.sub_mem _ (reg.mp hx s) (reg.mp hy s)))
  rw [← T.lr,map_sub,show T.R (x s) = T.R (y s) from congrFun h s, sub_self,map_zero]

def Z (x : C I k q) := x ∈ A k I d q ∧ ∃ y ∈ A k I e (q+1), D x = act T.R y
def B : ∀ {q}, C I k q → Prop
  | 0,x => ∃ y ∈ A k I e 0, x = act T.R y
  | _+1,x => ∃ b ∈ A k I d _, ∃ y ∈ A k I e _, x - D b = act T.R y

lemma closed {x : C I k q} {y : C I k (q+1)} (hy : y ∈ A k I e (q+1))
    (h : D x = act T.R y) : D y = 0 := by
  apply iR T (dreg hy) (Submodule.zero_mem _)
  rw [← comm,← h,DD,map_zero]

lemma criterion {x : C I k (q+1)} {y : C I k (q+2)}
    (hx : x ∈ A k I d _) (hy : y ∈ A k I e _) (h : D x = act T.R y)
    (hq : q+1 ≠ 5) : B T x ↔ ∀ s, cut (y s) = 0 := by
  constructor
  · rintro ⟨b,hb,z,hz,E⟩ s
    have H := congrArg D E
    rw [map_sub,DD,sub_zero,h,comm] at H
    rw [iR T hy (dreg hz) H]
    by_cases h5 : q+2 = 5
    · obtain rfl : q = 3 := by omega
      rw [uniq s]
      exact cutD hz
    exact small (reg.mp (dreg hz) s) h5
  intro ht
  obtain ⟨z,hz,rfl⟩ := exactP hy (closed T hy h) ht
  have H := Submodule.sub_mem _ hx (show act T.R z ∈ A k I d _ from
    reg.mpr fun s => T.rr (reg.mp hz s))
  obtain ⟨b,hb,hb'⟩ := exactP H (by rw [map_sub,comm,h,sub_self])
    (fun s => small (reg.mp H s) hq)
  exact ⟨b,hb,z,hz,by rw [hb',sub_sub_cancel]⟩

lemma onto (x : V I k) (hx : x ∈ W k I d) : ∃ y ∈ W k I e, cut (x - T.R y) = 0 := by
  obtain ⟨y,hy,h⟩ := surQ x hx
  exact ⟨T.L y,T.ll hy,by rw [T.rl]; exact h⟩

lemma emptyS (s : Simplex (5+1)) : False := by
  have H := Finset.card_le_univ (vs s)
  rw [size,Fintype.card_fin] at H
  omega

lemma other (hq : q+1 ≠ 4) : Has k (Z T (q := q+1)) (B T) 0 := by
  refine ⟨fun _ => 0,fun j => Fin.elim0 j,fun _ _ j => Fin.elim0 j,?_⟩
  rintro x ⟨hx,y,hy,h⟩
  refine ⟨0,?_⟩
  simp only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
  by_cases h5 : q+1 = 5
  · obtain rfl : q = 4 := by omega
    obtain ⟨z,hz,hz'⟩ := onto T (x topS) (widen (fun _ _ => trivial) (reg.mp hx _))
    let w : C I k 5 := fun _ => z
    have hw : w ∈ A k I e 5 := by
      apply reg.mpr
      intro s
      rw [uniq s]
      exact widen (fun i _ => ⟨i,rfl⟩) hz
    have H := Submodule.sub_mem _ hx (show act T.R w ∈ A k I d _ from
      reg.mpr fun s => T.rr (reg.mp hw s))
    obtain ⟨b,hb,hb'⟩ := exactP H (funext fun s => (emptyS s).elim)
      (fun s => by rw [uniq s]; exact hz')
    exact ⟨b,hb,w,hw,by rw [hb',sub_sub_cancel]⟩
  exact (criterion T hx hy h h5).mpr fun s => small (reg.mp hy s) (by omega)

lemma basisH {Y : Type} [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    (n : ℕ) (hn : finrank k Y = n) (p : C I k q → Y → Prop)
    (sum : ∀ (v : Fin n → C I k q) (w : Fin n → Y), (∀ i, p (v i) (w i)) →
      ∀ a : Fin n → k, p (∑ i, a i • v i) (∑ i, a i • w i))
    (sub : ∀ {x y a b}, p x a → p y b → p (x-y) (a-b))
    (sur : ∀ a, ∃ x, p x a)
    (toZ : ∀ {x a}, p x a → Z T x)
    (bd : ∀ {x a}, p x a → (B T x ↔ a = 0))
    (rep : ∀ x, Z T x → ∃ y a, p y a ∧ ∀ z, B T (y-z) → B T (x-z)) :
    Has k (Z T (q := q)) (B T) n := by
  let w := finBasisOfFinrankEq k Y hn
  choose v hv using fun i => sur (w i)
  refine ⟨v,fun i => toZ (hv i),fun a h => ?_,fun x hx => ?_⟩
  · exact Fintype.linearIndependent_iff.mp w.linearIndependent a ((bd (sum v w hv a)).mp h)
  obtain ⟨y,a,ha,H⟩ := rep x hx
  exact ⟨w.repr a, H _ ((bd (sub ha (sum v w hv _))).mpr (sub_eq_zero.mpr
    (w.sum_repr a).symm))⟩

section
variable [Fintype I]

lemma hzero : Has k (Z T (q := 0)) (B T) (Fintype.card I * num d - Fintype.card I * num e) := by
  let R : G k I e →ₗ[k] G k I d := (T.R.comp (G k I e).subtype).codRestrict _
    fun x => T.rr x.prop
  have ir : Function.Injective R := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    apply Subtype.ext
    apply injQ (widen (fun _ _ => trivial) x.prop)
    rw [← T.lr,show T.R x.val = 0 from congrArg Subtype.val h,map_zero]
  let S := LinearMap.range R
  let J : G k I d →ₗ[k] C I k 0 := LinearMap.pi fun _ => (G k I d).subtype
  have jr (x : G k I d) : J x ∈ A k I d 0 :=
    reg.mpr fun s => widen (fun _ h => h.elim) x.prop
  have dj (x : G k I d) : D (J x) = 0 := by
    funext s
    change x.val - (x.val - 0) = 0
    simp
  have := (gd (k := k) (I := I) d).1
  have := (gd (k := k) (I := I) e).1
  have rank := S.finrank_quotient_add_finrank
  rw [show finrank k S = finrank k (G k I e) from LinearMap.finrank_range_of_inj ir,
    (gd e).2,(gd d).2] at rank
  apply basisH T _ (show finrank k ((G k I d) ⧸ S) = _ by omega)
    (fun x a => ∃ z, x = J z ∧ a = S.mkQ z)
  · intro v w h a
    choose z hz hw using h
    exact ⟨∑ i, a i • z i,by simp [hz,map_sum],by simp [hw,map_sum]⟩
  · rintro _ _ _ _ ⟨z,rfl,rfl⟩ ⟨w,rfl,rfl⟩
    exact ⟨z-w,(map_sub _ _ _).symm,(map_sub _ _ _).symm⟩
  · intro a
    obtain ⟨z,rfl⟩ := S.mkQ_surjective a
    exact ⟨_,z,rfl,rfl⟩
  · rintro _ _ ⟨z,rfl,rfl⟩
    exact ⟨jr z,0,Submodule.zero_mem _,by rw [dj,map_zero]⟩
  · rintro _ _ ⟨z,rfl,rfl⟩
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y,hy,h⟩
      have E := congrArg D h
      rw [dj,comm] at E
      obtain ⟨u,hu,rfl⟩ := constP hy (iR T (dreg hy) (Submodule.zero_mem _) (by rw [map_zero,← E]))
      exact ⟨⟨u,hu⟩,Subtype.ext (congrFun h ⟨fun _ => 0,fun a b h => by omega⟩).symm⟩
    rintro ⟨z,rfl⟩
    exact ⟨fun _ => z.val,reg.mpr fun _ => widen (fun _ h => h.elim) z.prop,rfl⟩
  · rintro x ⟨hx,y,hy,h⟩
    obtain ⟨w,hw,rfl⟩ := exactP hy (closed T hy h) fun s => small (reg.mp hy s) (by decide)
    have H := Submodule.sub_mem _ hx (show act T.R w ∈ A k I d _ from
      reg.mpr fun s => T.rr (reg.mp hw s))
    obtain ⟨z,hz,he⟩ := constP H (by rw [map_sub,comm,h,sub_self])
    refine ⟨_,_,⟨⟨z,hz⟩,rfl,rfl⟩,?_⟩
    rintro a ⟨b,hb,hb'⟩
    refine ⟨b+w,Submodule.add_mem _ hb hw,?_⟩
    change x - act T.R w = J ⟨z,hz⟩ at he
    rw [map_add,← hb',← he]; abel

lemma hfour : Has k (Z T (q := 4)) (B T)
    (Fintype.card I * num (-e-6) - Fintype.card I * num (-d-6)) := by
  let R : N k I e →ₗ[k] N k I d :=
    (cut.comp (T.R.comp (N k I e).subtype)).codRestrict _
      fun x => cutN (T.rr (nmem.mp x.prop).1)
  have sr : Function.Surjective R := by
    intro x
    obtain ⟨y,hy,h⟩ := onto T x.val (nmem.mp x.prop).1
    rw [map_sub,(nmem.mp x.prop).2,sub_eq_zero] at h
    exact ⟨⟨cut y,cutN hy⟩,Subtype.ext ((T.cr y).trans h.symm)⟩
  have := (nd (k := k) (I := I) d).1
  have := (nd (k := k) (I := I) e).1
  have rank := R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sr,finrank_top,(nd d).2,(nd e).2] at rank
  let j := (N k I e).subtype.comp (LinearMap.ker R).subtype
  apply basisH T _ (show finrank k (LinearMap.ker R) = _ by omega)
    (fun x a => x ∈ A k I d 4 ∧ ∃ y ∈ A k I e 5, D x = act T.R y ∧ cut (y topS) = j a)
  · intro v w h a
    choose y hy hm hj using fun i => (h i).2
    exact ⟨Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (h i).1),
      ∑ i, a i • y i,Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hy i)),
      by simp [map_sum,hm],by simp [Finset.sum_apply,map_sum,hj]⟩
  · rintro _ _ _ _ ⟨hx,y,hy,h,h'⟩ ⟨hu,v,hv,g,g'⟩
    exact ⟨Submodule.sub_mem _ hx hu,y-v,Submodule.sub_mem _ hy hv,
      by rw [map_sub,h,g,map_sub],by rw [Pi.sub_apply,map_sub,h',g',map_sub]⟩
  · intro a
    have H : j a ∈ W k I e := (nmem.mp a.val.prop).1
    let y : C I k 5 := fun _ => j a
    have hy : y ∈ A k I e 5 := reg.mpr fun s => by
      rw [uniq s]
      exact widen (fun i _ => ⟨i,rfl⟩) H
    obtain ⟨x,hx,h⟩ := exactP (show act T.R y ∈ A k I d 5 from
      reg.mpr fun s => T.rr (reg.mp hy s)) (funext fun s => (emptyS s).elim)
      (fun s => show cut (T.R (j a)) = 0 from congrArg Subtype.val
        (show R a.val = 0 from a.prop))
    exact ⟨x,hx,y,hy,h,(nmem.mp a.val.prop).2⟩
  · rintro x a ⟨hx,y,hy,h,_⟩
    exact ⟨hx,y,hy,h⟩
  · rintro x a ⟨hx,y,hy,h,hj⟩
    rw [criterion T hx hy h (by decide)]
    exact ⟨fun H => Subtype.ext (Subtype.ext (hj.symm.trans (H topS))),
      fun E s => by rw [uniq s,hj,E,map_zero]⟩
  · rintro x ⟨hx,y,hy,h⟩
    have H : cut (y topS) ∈ N k I e := cutN (widen (fun _ _ => trivial) (reg.mp hy _))
    have E := cutD hx
    rw [h] at E
    have hR : (⟨_,H⟩ : N k I e) ∈ LinearMap.ker R := by
      apply Subtype.ext
      exact (T.cr _).trans E
    exact ⟨x,⟨_,hR⟩,⟨hx,y,hy,h,rfl⟩,fun _ => id⟩

def dim (r q : ℕ) (e d : ℤ) :=
  if q = 0 then r * num d - r * num e
  else if q = 4 then r * num (-e-6) - r * num (-d-6) else 0

lemma calcDim (q : ℕ) : Has k (Z T (q := q)) (B T) (dim (Fintype.card I) q e d) := by
  by_cases h : q = 4
  · subst q; exact hfour T
  cases q with
  | zero => exact hzero T
  | succ q => simpa [dim,h] using other T h

end

abbrev F := Fin 4
abbrev Mat (k : Type) [Field k] := V F k →ₗ[k] V F k

def M : Mat k where
  toFun := matM
  map_add' := by intros; funext r a; fin_cases r <;> simp [matM,mulP] <;> abel
  map_smul' := by intros; funext r a; fin_cases r <;> simp [matM,mulP,mul_add,mul_sub]

def H : Mat k where
  toFun := matMtilde
  map_add' := by intros; funext r a; fin_cases r <;> simp [matMtilde,mulP] <;> abel
  map_smul' := by intros; funext r a; fin_cases r <;> simp [matMtilde,mulP,mul_add,mul_sub]

lemma swap (i j : Fin 6) (a : Exp6) :
    expShift1 i (expShift1 j a) = expShift1 j (expShift1 i a) := by
  funext l; unfold expShift1; omega

lemma pair (i j : Fin 6) (a : Exp6) : expShift i j a = expShift1 j (expShift1 i a) := rfl

lemma mh (x : V F k) : M (H x) = -Q x := by
  funext r a
  fin_cases r <;> simp [M,H,Q,matM,matMtilde,mulP,mulQ,pair,swap] <;> abel

lemma hm (x : V F k) : H (M x) = -Q x := by
  funext r a
  fin_cases r <;> simp [M,H,Q,matM,matMtilde,mulP,mulQ,pair,swap] <;> abel

lemma mr {x : V F k} (h : x ∈ P k F d u) : M x ∈ P k F (d+1) u := by
  intro r
  let S := P k F (d+1) u
  fin_cases r
  · exact S.add_mem (S.add_mem (shift h 0 1) (shift h 1 2)) (shift h 2 3) 0
  · exact S.add_mem (S.add_mem (S.neg_mem (shift h 0 0)) (shift h 3 2)) (shift h 4 3) 0
  · exact S.add_mem (S.sub_mem (S.neg_mem (shift h 1 0)) (shift h 3 1)) (shift h 5 3) 0
  · exact S.sub_mem (S.sub_mem (S.neg_mem (shift h 2 0)) (shift h 4 1)) (shift h 5 2) 0

lemma hr {x : V F k} (h : x ∈ P k F d u) : H x ∈ P k F (d+1) u := by
  intro r
  let S := P k F (d+1) u
  fin_cases r
  · exact S.add_mem (S.sub_mem (shift h 5 1) (shift h 4 2)) (shift h 3 3) 0
  · exact S.sub_mem (S.add_mem (S.neg_mem (shift h 5 0)) (shift h 2 2)) (shift h 1 3) 0
  · exact S.add_mem (S.sub_mem (shift h 4 0) (shift h 2 1)) (shift h 0 3) 0
  · exact S.sub_mem (S.add_mem (S.neg_mem (shift h 3 0)) (shift h 1 1)) (shift h 0 2) 0

lemma cn (x : V I k) (r : I) (a : Exp6) (h : neg a) (i : Fin 6) :
    cut x r (expShift1 i a) = x r (expShift1 i a) := by
  apply if_pos
  intro j
  have := h j
  unfold expShift1
  split <;> omega

lemma mc (x : V F k) : cut (M (cut x)) = cut (M x) := by
  funext r a
  by_cases h : neg a
  · fin_cases r <;> simp only [show ∀ (y : V F k) (l : F), cut y l a = y l a from fun y l => if_pos h,
      M,LinearMap.coe_mk,AddHom.coe_mk,matM,mulP,fun l => cn x l a h]
  · simp [cut,h]

lemma hc (x : V F k) : cut (H (cut x)) = cut (H x) := by
  funext r a
  by_cases h : neg a
  · fin_cases r <;> simp only [show ∀ (y : V F k) (l : F), cut y l a = y l a from fun y l => if_pos h,
      H,LinearMap.coe_mk,AddHom.coe_mk,matMtilde,mulP,fun l => cn x l a h]
  · simp [cut,h]

def scalar (k : Type) [Field k] (d : ℤ) : Res k Unit (d-2) d where
  R := Q
  L := LinearMap.id
  rl _ := rfl
  lr _ := rfl
  rr h := qreg h (by omega)
  ll h := h
  cr x := by
    funext r a
    by_cases h : neg a
    · have E (i j) : cut x r (expShift i j a) = x r (expShift i j a) := by
        apply if_pos
        intro l
        have := h l
        unfold expShift
        split_ifs <;> omega
      change (if neg a then mulQ (cut x r) a else 0) = if neg a then mulQ (x r) a else 0
      simp only [mulQ,E]
    · simp [cut,h]

def sub (k : Type) [Field k] (d : ℤ) : Res k F (d-2) (d-1) where
  R := M
  L := -H
  rl x := by simp [mh]
  lr x := by simp [hm]
  rr h := by simpa only [show d-2+1 = d-1 by omega] using mr h
  ll h := by exact Submodule.neg_mem _ (by simpa only [show d-1-2+1 = d-2 by omega] using hr h)
  cr := mc

def quo (k : Type) [Field k] (d : ℤ) : Res k F (d-1) d where
  R := H
  L := -M
  rl x := by simp [hm]
  lr x := by simp [mh]
  rr h := by simpa only [show d-1+1 = d by omega] using hr h
  ll h := by exact Submodule.neg_mem _ (by simpa only [show d-2+1 = d-1 by omega] using mr h)
  cr := hc

lemma rel (x y : C I k q) (d : ℤ) :
    (∀ s r, IsOGRel k d s (x s r) (y s r)) ↔ ∃ z ∈ A k I (d-2) q, x-y = act Q z := by
  constructor
  · intro h
    unfold IsOGRel at h
    choose z hz he using h
    exact ⟨z,reg.mpr fun s => op.mpr (hz s),funext fun s => funext fun r => funext (he s r)⟩
  rintro ⟨z,hz,he⟩ s r
  exact ⟨z s r,op.mp (reg.mp hz s) r,fun a => congrFun (congrFun (congrFun he s) r) a⟩

lemma rel0 (x : C I k q) (m : ℤ) (he : m-2 = e) :
    (∀ s r, IsOGRel k m s (x s r) (fun _ => 0)) ↔ ∃ z ∈ A k I e q, x = act Q z := by
  have h := rel x 0 m
  rw [he,sub_zero] at h
  exact h

lemma sec (x : C I k q) (m n : ℤ) (hn : n-2 = d)
    (hl : ∀ {u y}, y ∈ P k I d u → T.L y ∈ P k I m u) :
    (∀ s, (∀ r, IsOP5 k m s (x s r)) ∧
      ∀ r, IsOGRel k n s (T.R (x s) r) (fun _ => 0)) ↔
      ∃ y ∈ A k I d q, x = act T.L y := by
  rw [forall_and]
  change (_ ∧ ∀ s r, IsOGRel k n s (act T.R x s r) (fun _ => 0)) ↔ _
  rw [rel0 _ _ hn]
  constructor
  · rintro ⟨hx,y,hy,h⟩
    refine ⟨y,hy,funext fun s => sub_eq_zero.mp ?_⟩
    apply injQ (widen (fun _ _ => trivial) (Submodule.sub_mem _
      (op.mpr (hx s)) (hl (reg.mp hy s))))
    rw [← T.lr,map_sub,T.rl,show T.R (x s) = Q (y s) from congrFun h s,sub_self,map_zero]
  rintro ⟨y,hy,rfl⟩
  exact ⟨fun s => op.mp (hl (reg.mp hy s)), y,hy,funext fun s => T.rl _⟩

lemma cancelL {x : C I k q} (hx : x ∈ A k I d q) (y : C I k q) (hy : y ∈ A k I e q) :
    act T.L x = act Q y ↔ x = act T.R y := by
  constructor
  · intro h
    funext s
    apply sub_eq_zero.mp
    apply injQ (widen (fun _ _ => trivial) (Submodule.sub_mem _
      (reg.mp hx s) (T.rr (reg.mp hy s))))
    rw [← T.rl,map_sub,T.lr,show T.L (x s) = Q (y s) from congrFun h s,sub_self,map_zero]
  · rintro rfl
    exact funext fun s => T.lr _

def vz (m n : ℤ) (x : C I k q) :=
  (∀ s, (∀ r, IsOP5 k m s (x s r)) ∧ ∀ r, IsOGRel k n s (T.R (x s) r) (fun _ => 0)) ∧
  ∀ s r, IsOGRel k m s (D x s r) (fun _ => 0)

def vb (m n : ℤ) : ∀ {q}, C I k q → Prop
  | 0,x => ∀ s r, IsOGRel k m s (x s r) (fun _ => 0)
  | _+1,x => ∃ b : C I k _, (∀ s, (∀ r, IsOP5 k m s (b s r)) ∧
      ∀ r, IsOGRel k n s (T.R (b s) r) (fun _ => 0)) ∧
      ∀ s r, IsOGRel k m s (x s r) (D b s r)

lemma transfer [Fintype I] (m n : ℤ) (he : m-2 = e) (hn : n-2 = d)
    (hl : ∀ {u y}, y ∈ P k I d u → T.L y ∈ P k I m u) :
    Has k (vz T m n (q := q)) (vb T m n) (dim (Fintype.card I) q e d) := by
  have E (x : C I k q) : vz T m n x ↔ ∃ z, Z T z ∧ x = act T.L z := by
    rw [vz,sec T x m n hn hl,rel0 _ _ he]
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,y,hy,h⟩
      rw [comm] at h
      exact ⟨z,⟨hz,y,hy,(cancelL T (dreg hz) y hy).mp h⟩,rfl⟩
    rintro ⟨z,⟨hz,y,hy,h⟩,rfl⟩
    exact ⟨⟨z,hz,rfl⟩,y,hy,by rw [comm]; exact (cancelL T (dreg hz) y hy).mpr h⟩
  have J (x : C I k q) (hx : x ∈ A k I d q) : vb T m n (act T.L x) ↔ B T x := by
    cases q with
    | zero =>
      rw [vb,rel0 _ _ he,B]
      exact exists_congr fun y => and_congr_right (cancelL T hx y)
    | succ q =>
      rw [vb,B]
      constructor
      · rintro ⟨b,hb,h⟩
        obtain ⟨w,hw,rfl⟩ := (sec T b m n hn hl).mp hb
        rw [rel,he,comm,← map_sub] at h
        obtain ⟨y,hy,h⟩ := h
        exact ⟨w,hw,y,hy,(cancelL T (Submodule.sub_mem _ hx (dreg hw)) y hy).mp h⟩
      rintro ⟨w,hw,y,hy,h⟩
      refine ⟨_,(sec T _ m n hn hl).mpr ⟨w,hw,rfl⟩,?_⟩
      rw [rel,he,comm,← map_sub]
      exact ⟨y,hy,(cancelL T (Submodule.sub_mem _ hx (dreg hw)) y hy).mpr h⟩
  obtain ⟨v,hv,hi,hs⟩ := calcDim T q
  have regsum (a : Fin (dim (Fintype.card I) q e d) → k) :
      ∑ i, a i • v i ∈ A k I d q :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i).1
  refine ⟨fun i => act T.L (v i),fun i => (E _).mpr ⟨_,hv i,rfl⟩,fun a h => ?_,fun x hx => ?_⟩
  · apply hi a
    apply (J _ (regsum a)).mp
    simpa only [map_sum,map_smul] using h
  obtain ⟨z,hz,rfl⟩ := (E _).mp hx
  obtain ⟨a,ha⟩ := hs z hz
  exact ⟨a,by simpa only [map_sub,map_sum,map_smul] using
    (J _ (Submodule.sub_mem _ hz.1 (regsum a))).mpr ha⟩

lemma fs {n : ℕ} (f : Fin n → k) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum,Fin.sum_univ_succ,ih]

lemma has4 {X Y : C F k q → Prop} {n : ℕ} (h : Has k X Y n) :
    HasCohomDim4 k X Y n := by
  obtain ⟨v,hv,hi,hs⟩ := h
  have E (a : Fin n → k) :
      (fun s r b => finSum (fun i => a i * v i s r b)) = ∑ i, a i • v i := by
    funext s r b
    simp [fs,Finset.sum_apply]
  refine ⟨v,hv,fun a h => hi a (by rwa [← E]),fun x hx => ?_⟩
  obtain ⟨a,ha⟩ := hs x hx
  refine ⟨a,?_⟩
  rw [← E] at ha
  exact ha

lemma diff4 (x : C F k q) : cechDiff4 x = D x :=
  funext fun s => funext fun r => funext fun a => (scalarAlt (fun i => x (s.face i)) r a).symm

lemma scalarDim (k : Type) [Field k] (q : ℕ) (d : ℤ) :
    HasCohomDim1 k (IsOGCocycle k d q) (IsOGCoboundary k d q) (dim 1 q (d-2) d) := by
  let j {q : ℕ} (x : Simplex q → Exp6 → k) : C Unit k q := fun s _ => x s
  have dj {q} (x : Simplex q → Exp6 → k) : j (cechDiff1 x) = D (j x) :=
    funext fun s => funext fun r => funext fun a => (scalarAlt (fun i => j x (s.face i)) r a).symm
  have R {q} (x : Simplex q → Exp6 → k) :
      (∀ s, IsOP5 k d s (x s)) ↔ j x ∈ A k Unit d q := by
    simp only [reg,op,j,forall_const]
  have L {q} (x y : Simplex q → Exp6 → k) :
      (∀ s, IsOGRel k d s (x s) (y s)) ↔ ∃ z ∈ A k Unit (d-2) q, j x - j y = act Q z := by
    rw [← rel]
    simp [j]
  have L0 {q} (x : Simplex q → Exp6 → k) :
      (∀ s, IsOGRel k d s (x s) (fun _ => 0)) ↔ ∃ z ∈ A k Unit (d-2) q, j x = act Q z := by
    have h := L x 0
    rw [show j (0 : Simplex q → Exp6 → k) = 0 from rfl,sub_zero] at h
    exact h
  have E (x : Simplex q → Exp6 → k) : IsOGCocycle k d q x ↔ Z (scalar k d) (j x) := by
    rw [IsOGCocycle,R,L0,dj]
    rfl
  have J (x : Simplex q → Exp6 → k) : IsOGCoboundary k d q x ↔ B (scalar k d) (j x) := by
    cases q with
    | zero =>
      rw [IsOGCoboundary,L0]
      rfl
    | succ q =>
      rw [IsOGCoboundary,B]
      constructor
      · rintro ⟨b,hb,h⟩
        rw [L,dj] at h
        exact ⟨j b,(R _).mp hb,h⟩
      rintro ⟨b,hb,h⟩
      refine ⟨fun s => b s (),(R _).mpr hb,?_⟩
      rw [L,dj]
      exact h
  have h := calcDim (scalar k d) q
  rw [Fintype.card_unit] at h
  obtain ⟨v,hv,hi,hs⟩ := h
  refine ⟨fun i s => v i s (),fun i => (E _).mpr (hv i),fun a ha => ?_,fun x hx => ?_⟩
  · apply hi a
    have e : (∑ i, a i • v i) = j (fun s b => finSum (fun i => a i * v i s () b)) := by
      funext s r b
      cases r
      simp [fs,Finset.sum_apply,j]
    rw [e]
    exact (J _).mp ha
  obtain ⟨a,ha⟩ := hs _ ((E _).mp hx)
  refine ⟨a,(J _).mpr ?_⟩
  convert ha using 1
  funext s r b
  cases r
  simp [fs,Finset.sum_apply,j]

lemma bc (n m : ℕ) : binom n m = n.choose m := by
  induction n generalizing m with
  | zero => cases m <;> simp [binom]
  | succ n ih => cases m <;> simp [binom,ih,Nat.choose_succ_succ]

lemma dif (d e : ℤ) (h : e = d-1) :
    4 * num d - 4 * num e = if 0 ≤ d then 4 * (d+4).toNat.choose 4 else 0 := by
  unfold num
  split
  · rw [show (e+5).toNat = (d+4).toNat by omega,
      show (d+5).toNat = (d+4).toNat + 1 by omega,Nat.choose_succ_succ' _ 4,show 4+1 = (5 : ℕ) by rfl]
    omega
  rw [Nat.choose_eq_zero_of_lt (show (d+5).toNat < 5 by omega)]
  simp

lemma doEq (q : ℕ) (d : ℤ) : dimO q d = dim 1 q (d-2) d := by
  simp only [dimO,dim,bc,num,one_mul]
  split_ifs <;> try omega
  all_goals first
    | (congr 2 <;> omega)
    | (symm; apply Nat.sub_eq_zero_of_le; rw [Nat.choose_eq_zero_of_lt (by omega)]; omega)

lemma dsEq (q : ℕ) (d : ℤ) : dimS q d = dim 4 q (d-2) (d-1) := by
  rw [dim,dif _ _ (by omega),dif _ _ (by omega)]
  simp only [dimS,bc]
  split_ifs <;> first | omega | (congr 2 <;> omega)

lemma deEq (q : ℕ) (d : ℤ) : dimE q d = dim 4 q (d-1) d := by
  rw [dim,dif _ _ (by omega),dif _ _ (by omega)]
  simp only [dimE,bc]
  split_ifs <;> first | omega | (congr 2 <;> omega)

end
end Grass

open Grass
theorem OMA.solution : type_of% @OMA.S_mo_381668.main := by
  intro k _ _ q d
  rw [doEq,dsEq,deEq]
  refine ⟨scalarDim k q d,has4 ?_,has4 ?_⟩
  · have h := transfer (q := q) (sub k d) d (d+1) rfl (by omega) (by
      intro u y hy
      exact Submodule.neg_mem _ (by simpa only [show d-1+1 = d by omega] using hr hy))
    have Zs : IsSubCocycle k d q = vz (sub k d) d (d+1) := by
      funext x
      rw [IsSubCocycle,diff4]
      rfl
    have Bs : IsSubCoboundary k d q = vb (sub k d) d (d+1) := by
      funext x
      cases q with
      | zero => rfl
      | succ q => simp only [IsSubCoboundary,diff4,vb]; rfl
    rw [Zs,Bs]
    exact h
  · have h := transfer (q := q) (quo k d) (d+1) (d+2) (by omega) (by omega) (by
      intro u y hy
      exact Submodule.neg_mem _ (mr hy))
    have Zs : IsQuotCocycle k d q = vz (quo k d) (d+1) (d+2) := by
      funext x
      rw [IsQuotCocycle,diff4]
      rfl
    have Bs : IsQuotCoboundary k d q = vb (quo k d) (d+1) (d+2) := by
      funext x
      cases q with
      | zero => rfl
      | succ q => simp only [IsQuotCoboundary,diff4,vb]; rfl
    rw [Zs,Bs]
    exact h
