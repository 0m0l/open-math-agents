import OMAStatements.S_weak_2_random_upward_closed
open OMA.S_weak_2_random_upward_closed MeasureTheory Set Encodable
open scoped ENNReal
namespace OMA_Helpers
abbrev W := List Bool
abbrev X := ℕ → Bool

noncomputable def w (n : ℕ) : ℝ := (2:ℝ)⁻¹ ^ n
lemma wp (n : ℕ) : 0 < w n := by unfold w; positivity
lemma wa (m n : ℕ) : w (m+n) = w m * w n := pow_add _ _ _
lemma wm {m n : ℕ} (h : m ≤ n) : w n ≤ w m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

abbrev C := OMA.S_weak_2_random_upward_closed.cylinder
lemma prob : IsProbabilityMeasure coin := by unfold coin; infer_instance

lemma ce (s : W) : C s = (↑(Finset.range s.length) : Set ℕ).pi
    (fun i => {s.getD i false}) := by
  ext x
  simp +contextual [C, OMA.S_weak_2_random_upward_closed.cylinder, Set.mem_pi, Fin.forall_iff]

lemma cm (s : W) : MeasurableSet (C s) := by
  rw [ce]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _

lemma cw (s : W) : coin.real (C s) = w s.length := by
  rw [ce, measureReal_def]
  unfold coin
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [PMF.uniformOfFintype_apply, w]

lemma ic (x : X) (n : ℕ) : x ∈ C (initSeg x n) := by
  intro i
  have h : i.val < n := by simpa [initSeg] using i.isLt
  simp [List.getD, initSeg, h]

lemma ci {x : X} {s : W} (h : x ∈ C s) : initSeg x s.length = s := by
  apply List.ext_getElem
  · simp [initSeg]
  intro i hi hj
  simpa [initSeg, List.getD, hj] using h ⟨i,hj⟩

lemma itake (x : X) {m n : ℕ} (h : m ≤ n) : (initSeg x n).take m = initSeg x m := by
  apply List.ext_getElem
  · simp [initSeg,h]
  intro i hi hj
  simp [initSeg]

lemma cp {x : X} {a b : W} (h : x ∈ C a) (g : x ∈ C b) (l : a.length ≤ b.length) :
    a <+: b := by
  have e : b.take a.length = a := by
    calc
      _ = (initSeg x b.length).take a.length := by rw [ci g]
      _ = a := (itake x l).trans (ci h)
  exact e ▸ List.take_prefix a.length b

lemma disj {a b : W} (h : ¬ a <+: b) (g : ¬ b <+: a) : Disjoint (C a) (C b) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases le_total a.length b.length with l|l
  · exact h (cp hx hy l)
  · exact g (cp hy hx l)

lemma kraft {S : Set W} (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ a <+: b)
    (F : Finset W) (hf : ↑F ⊆ S) :
    ∑ a ∈ F, w a.length = coin.real (⋃ a ∈ F, C a) := by
  have := prob
  simp_rw [← cw]
  exact (measureReal_biUnion_finset (μ := coin) (s := F) (f := C)
    (fun a ha b hb hn => disj (h a (hf ha) b (hf hb) hn) (h b (hf hb) a (hf ha) hn.symm))
    (fun a _ => cm a)).symm

open Primrec
open Nat.Partrec (Code)
variable {A B D : Type} [Primcodable A] [Primcodable B] [Primcodable D]

lemma pall {n : A → ℕ} {P : A → ℕ → Prop} (hn : Primrec n)
    (hp : PrimrecPred fun z : A × ℕ => P z.1 z.2) :
    PrimrecPred fun a => ∀ j < n a, P a j :=
  (show PrimrecRel (fun j a => P a j) from hp.primrecRel.swap).forall_mem_list.comp (list_range.comp hn) .id |>.of_eq (by simp)

lemma pex {n : A → ℕ} {P : A → ℕ → Prop} (hn : Primrec n)
    (hp : PrimrecPred fun z : A × ℕ => P z.1 z.2) :
    PrimrecPred fun a => ∃ j < n a, P a j :=
  (show PrimrecRel (fun j a => P a j) from hp.primrecRel.swap).exists_mem_list.comp (list_range.comp hn) .id |>.of_eq (by simp)

lemma plist {l : A → List B} {P : A → B → Prop} (hl : Primrec l)
    (hp : PrimrecPred fun z : A × B => P z.1 z.2) :
    PrimrecPred fun a => ∀ j ∈ l a, P a j :=
  (show PrimrecRel (fun j a => P a j) from hp.primrecRel.swap).forall_mem_list.comp hl .id

lemma pnodup : PrimrecPred (fun l : List A => l.Nodup) := by
  classical
  have hh : Primrec fun z : A × List A × Bool =>
      decide (z.1 ∉ z.2.1) && z.2.2 := by
    have hm : PrimrecPred fun z : A × List A × Bool => z.1 ∈ z.2.1 :=
      ((Primrec.eq (α := A)).exists_mem_list.comp (fst.comp snd) fst).of_eq
        (by simp)
    exact Primrec.and.comp hm.not.decide (snd.comp snd)
  let F : List A → Bool := fun l => l.rec true
    (fun a l b => decide (a ∉ l) && b)
  have hF : Primrec F := list_rec .id (const true) (hh.comp snd).to₂
  apply Primrec.primrecPred
  refine hF.of_eq ?_
  intro l
  induction l with
  | nil => simp [F]
  | cons a l ih => simp [F] at ih ⊢; rw [ih]

lemma ppow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
lemma ple {a b : A → ℕ} (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun z => a z ≤ b z := nat_le.comp ha hb
lemma peq {a b : A → B} (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun z => a z = b z := Primrec.eq.comp ha hb

def runs (c : Code) (a : A) (b : B) (t : ℕ) : Prop :=
  Code.evaln t c (encode a) = some (encode b)

lemma prun (c : Code) {a : D → A} {b : D → B} {t : D → ℕ}
    (ha : Primrec a) (hb : Primrec b) (ht : Primrec t) :
    PrimrecPred fun z => runs c (a z) (b z) (t z) :=
  peq (Code.primrec_evaln.comp ((ht.pair (const c)).pair (Primrec.encode.comp ha)))
    (option_some.comp (Primrec.encode.comp hb))

lemma getcode {f : A →. B} (h : Partrec f) :
    ∃ c : Code, ∀ a b, b ∈ f a ↔ ∃ t, runs c a b t := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp h
  refine ⟨c, fun a b => ?_⟩
  change _ ↔ ∃ t, encode b ∈ Code.evaln t c (encode a)
  rw [← Code.evaln_complete, hc]
  simp [Part.mem_map_iff]

def num (A : Type) [Primcodable A] [Inhabited A] (n : ℕ) := (decode (α := A) n).getD default
lemma pnum [Inhabited A] : Primrec (num A) :=
  option_getD.comp Primrec.decode (const _)
@[simp] lemma num_enc [Inhabited A] (x : A) : num A (encode x) = x := by simp [num]

def acc (l : List ℕ) : ℕ × ℕ := l.foldr
    (fun d q => (q.1 * 2^d + q.2, q.2 * 2^d)) (0,1)

lemma pacc : Primrec acc := by
  unfold acc
  refine list_foldr (h := fun (_ : List ℕ) (z : ℕ × ℕ × ℕ) =>
    (z.2.1 * 2^z.1 + z.2.2, z.2.2 * 2^z.1)) .id (const (0,1)) ?_
  exact ((nat_add.comp (nat_mul.comp (fst.comp (snd.comp snd))
    (ppow.comp (const 2) (fst.comp snd))) (snd.comp (snd.comp snd))).pair
    (nat_mul.comp (snd.comp (snd.comp snd)) (ppow.comp (const 2) (fst.comp snd)))).to₂

lemma accval (l : List ℕ) :
    0 < (acc l).2 ∧ ((acc l).1 : ℝ) / (acc l).2 = (l.map w).sum := by
  induction l with
  | nil => simp [acc]
  | cons d l ih =>
    change 0 < (acc l).2 * 2^d ∧
      (((acc l).1 * 2^d + (acc l).2 : ℕ) : ℝ) / ((↑((acc l).2 * 2^d : ℕ)) : ℝ) = _
    have h := ih.1
    refine ⟨by positivity, ?_⟩
    simp only [List.map_cons, List.sum_cons, ← ih.2, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, w, inv_pow]
    field_simp
    ring

def step (b : ℕ) (p : ℕ × W) : ℕ × W :=
  if b ≤ 2*p.1 then (2*p.1-b, p.2 ++ [true]) else (2*p.1,p.2 ++ [false])
def bs (l : List ℕ) (n : ℕ) := (step (acc l).2)^[n] ((acc l).1, [])

lemma pbs : Primrec₂ bs := by
  refine (nat_iterate (h := fun z p => step (acc z.1).2 p) snd
    ((fst.comp (pacc.comp fst)).pair (const [])) ?_).to₂
  change Primrec fun z : (List ℕ × ℕ) × ℕ × W => step (acc z.1.1).2 z.2
  have hb : Primrec (fun z : (List ℕ × ℕ) × ℕ × W => (acc z.1.1).2) :=
    snd.comp (pacc.comp (fst.comp fst))
  have ha : Primrec (fun z : (List ℕ × ℕ) × ℕ × W => 2 * z.2.1) :=
    nat_mul.comp (const 2) (fst.comp snd)
  exact Primrec.ite (ple hb ha)
    ((nat_sub.comp ha hb).pair (list_append.comp (snd.comp snd) (const [true])))
    (ha.pair (list_append.comp (snd.comp snd) (const [false])))

lemma bsucc (l n) : bs l (n+1) = step (acc l).2 (bs l n) := Function.iterate_succ_apply' _ _ _
lemma blen (l n) : (bs l n).2.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bsucc]; unfold step; split <;> simp [ih]

lemma bpref (l) {m n} (h : m ≤ n) : (bs l m).2 <+: (bs l n).2 := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n h ih =>
    apply ih.trans
    rw [bsucc]
    unfold step
    split <;> exact List.prefix_append _ _

noncomputable def remn (l : List ℕ) (n : ℕ) : ℝ := ((bs l n).1 : ℝ) / (acc l).2

lemma bsmall (l) (hl : ((l : List ℕ).map w).sum < 1) (n) : remn l n < 1 := by
  have hp := (accval l).1
  unfold remn
  induction n with
  | zero => exact (accval l).2.trans_lt hl
  | succ n ih =>
    rw [bsucc]
    rw [div_lt_one (by positivity)] at ih ⊢
    norm_cast at ih ⊢
    unfold step
    split <;> dsimp <;> omega

lemma beq (l r : List ℕ) (n) (h : (bs l n).2 = (bs r n).2) :
    (r.map w).sum - (l.map w).sum = w n * (remn r n - remn l n) := by
  induction n with
  | zero =>
    rw [← (accval r).2, ← (accval l).2]
    simp [remn,bs,w]
  | succ n ih =>
    have he : (bs l n).2 = (bs r n).2 := by
      rw [bsucc, bsucc] at h
      unfold step at h
      split_ifs at h <;> exact List.append_inj_left h (by simp [blen])
    rw [ih he, show w (n+1) = w n * 2⁻¹ from pow_succ _ _]
    have hl := (accval l).1
    have hr := (accval r).1
    unfold remn
    rw [bsucc, bsucc] at h ⊢
    unfold step at h ⊢
    split_ifs at h ⊢ with a b c <;> try simp [he] at h
    all_goals dsimp only
    all_goals try rw [Nat.cast_sub (by assumption), Nat.cast_sub (by assumption)]
    all_goals push_cast; field_simp <;> ring

def N (s : W) := Nat.pair s.length (encode s)
lemma nl (s : W) : s.length ≤ N s := Nat.left_le_pair _ _
lemma ni : Function.Injective N := by
  intro s t h
  have hh := congrArg (fun n => (Nat.unpair n).2) h
  simpa [N] using hh
lemma pn : Primrec N := Primrec₂.natPair.comp list_length Primrec.encode

lemma graph {M : W → W → ℕ → Prop}
    (hM : PrimrecPred fun z : W × W × ℕ => M z.1 z.2.1 z.2.2)
    (hu : ∀ p a b i j, M p a i → M p b j → a = b) :
    ∃ g : W →. W, Partrec g ∧ ∀ p a, a ∈ g p ↔ ∃ i, M p a i := by
  classical
  let T (p : W) (n : ℕ) := num (W × ℕ) n
  let H (p : W) (n : ℕ) := if M p (T p n).1 (T p n).2 then some (T p n).1 else none
  have h : Primrec₂ H := by
    have e : Primrec (fun z : W × ℕ => T z.1 z.2) := pnum.comp snd
    exact (Primrec.ite (hM.comp (fst.pair e)) (option_some.comp (fst.comp e)) (const none)).to₂
  refine ⟨_, Partrec.rfindOpt h.to_comp, fun p a => ?_⟩
  have one : ∀ b, b ∈ Nat.rfindOpt (H p) → ∃ i, M p b i := by
    intro b hb
    obtain ⟨n,hn⟩ := Nat.rfindOpt_spec hb
    unfold H at hn
    split at hn
    · simp at hn; subst b; exact ⟨_,by assumption⟩
    · simp at hn
  refine ⟨one a, ?_⟩
  rintro ⟨i,hi⟩
  have hd : (Nat.rfindOpt (H p)).Dom :=
    Nat.rfindOpt_dom.mpr ⟨encode (a,i),a,by simp only [H,T,num_enc,hi,if_true]; rfl⟩
  have hb : (Nat.rfindOpt (H p)).get hd ∈ Nat.rfindOpt (H p) := ⟨hd,rfl⟩
  obtain ⟨j,hj⟩ := one _ hb
  rwa [hu _ _ _ _ _ hj hi] at hb

lemma desc {K : W → ℕ} (hk : IsUniversalK K) {S B : ℕ → W}
    (ps : Primrec S) (pb : Primrec B)
    (hb : ∀ i j, B i <+: B j → i = j) :
    ∃ c, ∀ i (x : X), x ∈ C (S i) →
      K (initSeg x (N (S i))) + (S i).length ≤ N (S i) + (B i).length + c := by
  obtain ⟨f,hf,_⟩ := hk.1
  obtain ⟨e,he⟩ := getcode hf.1
  let L i := N (S i) - (S i).length
  let M (p a : W) (n : ℕ) :=
    (p = true :: p.tail ∧ runs e p.tail a n) ∨
    (p = false :: (B n ++ p.drop ((B n).length+1)) ∧
     p.length = (B n).length + 1 + L n ∧ a = S n ++ p.drop ((B n).length+1))
  have hm : PrimrecPred fun z : W × W × ℕ => M z.1 z.2.1 z.2.2 := by
    have b : Primrec fun z : W × W × ℕ => B z.2.2 := pb.comp (snd.comp snd)
    have s : Primrec fun z : W × W × ℕ => S z.2.2 := ps.comp (snd.comp snd)
    have a := succ.comp (list_length.comp b)
    have d := list_drop.comp a (fst (α := W))
    exact ((peq fst (list_cons.comp (const true) (list_tail.comp fst))).and
      (prun e (list_tail.comp fst) (fst.comp snd) (snd.comp snd))).or
      ((peq fst (list_cons.comp (const false) (list_append.comp b d))).and
        ((peq (list_length.comp fst) (nat_add.comp a
          (nat_sub.comp (pn.comp s) (list_length.comp s)))).and
          (peq (fst.comp snd) (list_append.comp s d))))
  have uniq : ∀ p q a b i j, M p a i → M q b j → p <+: q → p = q ∧ a = b := by
    intro p q a b i j ha hb' hp
    obtain ⟨r,hr⟩ := hp
    rcases ha with ⟨ha,h1⟩|⟨ha,la,rfl⟩ <;> rcases hb' with ⟨hb',h2⟩|⟨hb',lb,rfl⟩ <;>
      have ht := (congrArg (· ++ r) ha.symm).trans (hr.trans hb') <;> simp only [List.cons_append,
        List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and] at ht
    · have h1' := (he _ _).mpr ⟨_,h1⟩
      have h2' := (he _ _).mpr ⟨_,h2⟩
      have eq : p.tail = q.tail := by
        by_contra hn
        exact hf.2.1 _ _ hn h1'.1 h2'.1 ⟨_,ht⟩
      rw [eq] at h1'
      exact ⟨ha.trans ((congrArg (true :: ·) eq).trans hb'.symm),Part.mem_unique h1' h2'⟩
    · have ij : i = j := by
        rw [List.append_assoc] at ht
        rcases List.append_eq_append_iff.mp ht with ⟨t,h,_⟩|⟨t,h,_⟩
        · exact hb _ _ ⟨t,h.symm⟩
        · exact (hb _ _ ⟨t,h.symm⟩).symm
      subst j
      have hpq : p = q := List.IsPrefix.eq_of_length ⟨r,hr⟩ (la.trans lb.symm)
      simp [hpq]
  obtain ⟨g,hg,hg'⟩ := graph (M := M) hm (fun p a b i j u v =>
    (uniq p p a b i j u v (List.prefix_refl _)).2)
  have mg : IsMachine g := by
    refine ⟨hg, ?_, ?_⟩
    · intro p q hn hp hq hpq
      obtain ⟨i,hi⟩ := (hg' p _).mp ⟨hp,rfl⟩
      obtain ⟨j,hj⟩ := (hg' q _).mp ⟨hq,rfl⟩
      exact hn (uniq _ _ _ _ _ _ hi hj hpq).1
    · intro a
      obtain ⟨p,hp⟩ := hf.2.2 a
      obtain ⟨t,ht⟩ := (he _ _).mp hp
      exact ⟨true :: p,(hg' _ _).mpr ⟨t,Or.inl ⟨rfl,ht⟩⟩⟩
  obtain ⟨c,hc⟩ := hk.2 g mg
  refine ⟨c+1, fun i x hx => ?_⟩
  let a := initSeg x (N (S i))
  let t := a.drop (S i).length
  have ht : t.length = L i := by simp [t,a,L,initSeg]
  have ha : S i ++ t = a := by
    have h : a.take (S i).length = S i := (itake x (nl _)).trans (ci hx)
    exact (congrArg (· ++ t) h.symm).trans (List.take_append_drop _ _)
  let p := false :: (B i ++ t)
  have hp : a ∈ g p := by
    refine (hg' _ _).mpr ⟨i, Or.inr ?_⟩
    simp [p, ht,ha, Nat.add_right_comm]
  have hkm : KM g a ≤ p.length := Nat.sInf_le (show p.length ∈
    {l | ∃ u : W, u.length = l ∧ a ∈ g u} from ⟨p,rfl,hp⟩)
  have hl : p.length = (B i).length + L i + 1 := by simp [p,ht]
  have := hc a
  change K a + _ ≤ _
  have := nl (S i)
  unfold L at hl
  omega

lemma samepre {a b c : W} (h : a <+: c) (g : b <+: c) (l : a.length = b.length) :
    a = b := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact List.append_inj_left (hp.trans hq.symm) l

lemma alloc {K : W → ℕ} (hk : IsUniversalK K) {D : ℕ → ℕ} {S : ℕ → W}
    (pd : Primrec D) (ps : Primrec S)
    (bound : ∀ n, ∑ i ∈ Finset.range n, w (D i) ≤ 8) :
    ∃ c, ∀ i (x : X), x ∈ C (S i) →
      K (initSeg x (N (S i))) + (S i).length ≤ N (S i) + D i + c := by
  let l i := (List.range i).map (fun j => D j + 4)
  let u i := (D i+5) :: l i
  let B i := (bs (u i) (D i + 5)).2
  have pl : Primrec l :=
    list_map list_range ((nat_add.comp (pd.comp snd) (const 4)).to₂)
  have pb : Primrec B := snd.comp (pbs.comp (list_cons.comp (nat_add.comp pd (const 5)) pl) (nat_add.comp pd (const 5)))
  have eq (i) : ((l i).map w).sum = (∑ j ∈ Finset.range i, w (D j)) * w 4 := by
    induction i with
    | zero => simp [l]
    | succ i ih =>
      unfold l at *
      rw [List.range_succ, List.map_append, List.map_append,List.sum_append, ih,
        Finset.sum_range_succ,add_mul]
      simp [wa]
  have lt (i) : ((l i).map w).sum < 1 := by
    rw [eq]
    norm_num [w] at *
    linarith [bound i]
  have half (i) : w (D i + 4) = 2 * w (D i + 5) := by
    rw [wa,wa]; norm_num [w]; ring
  have ue (i) : ((u i).map w).sum = w (D i + 5) + ((l i).map w).sum := by simp [u]
  have ul (i) : ((u i).map w).sum < 1 := by
    have hh := lt (i+1)
    rw [eq, Finset.sum_range_succ,add_mul,← wa,half] at hh
    rw [ue,eq]
    linarith [wp (D i+5)]
  have dif (i j) (h : i < j) : ¬ (B i <+: B j ∨ B j <+: B i) := by
    intro ht
    let m := min (D i+5) (D j+5)
    have hi : (bs (u i) m).2 <+: B i := bpref _ (min_le_left _ _)
    have hj : (bs (u j) m).2 <+: B j := bpref _ (min_le_right _ _)
    have he : (bs (u i) m).2 = (bs (u j) m).2 := by
      rcases ht with t|t
      · exact samepre (hi.trans t) hj (by simp [blen])
      · exact samepre hi (hj.trans t) (by simp [blen])
    have hh := beq _ _ _ he
    have hr : 0 ≤ remn (u i) m := by unfold remn; positivity
    have hv : ((u j).map w).sum - ((u i).map w).sum < w m := by
      rw [hh]
      exact mul_lt_of_lt_one_right (wp _) (by linarith [bsmall _ (ul j) m])
    have le : ((l (i+1)).map w).sum ≤ ((l j).map w).sum := by
      rw [eq,eq]
      exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono h) (fun _ _ _ => (wp _).le)) (wp _).le
    have hm : w m = w (D i + 5) ∨ w m = w (D j + 5) := by
      unfold m
      rcases min_choice (D i+5) (D j+5) with t|t <;> simp [t]
    rw [eq,eq, Finset.sum_range_succ, add_mul, ← wa, half] at le
    rw [ue,ue,eq,eq] at hv
    rcases hm with hm|hm <;> linarith [wp (D i+5),wp (D j+5)]
  obtain ⟨c,hc⟩ := desc hk ps pb (fun i j h => le_antisymm
    (le_of_not_gt fun t => dif j i t (.inr h)) (le_of_not_gt fun t => dif i j t (.inl h)))
  refine ⟨5+c, fun i x hx => ?_⟩
  have h := hc i x hx
  unfold B at h
  rw [blen] at h
  omega

lemma geom (F : Finset ℕ) : ∑ i ∈ F, w i ≤ 2 := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, w i = 2 - 2 * w n := by
    intro n
    induction n with
    | zero => norm_num [w]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,wa]
      norm_num [w]
      ring
  obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range F
  exact (Finset.sum_le_sum_of_subset_of_nonneg hn (fun i _ _ => (wp i).le)).trans
    ((h n).le.trans (by linarith [wp n]))

abbrev Req := W × ℕ
lemma kc {K : W → ℕ} (hk : IsUniversalK K) {R : Req → ℕ → Prop}
    (pr : PrimrecPred fun z : Req × ℕ => R z.1 z.2)
    (bound : ∀ F : Finset Req, (∀ a ∈ F, ∃ t, R a t) → ∑ a ∈ F, w a.2 ≤ 6) :
    ∃ c, ∀ a t, R a t → ∀ x : X, x ∈ C a.1 →
      K (initSeg x (N a.1)) + a.1.length ≤ N a.1 + a.2 + c := by
  classical
  let U := num (Req × ℕ)
  let V i := R (U i).1 (U i).2
  let P i := V i ∧ ∀ j < i, ¬ (V j ∧ (U j).1 = (U i).1)
  have pu : Primrec U := pnum
  have pv : PrimrecPred V := pr.comp pu
  have pp : PrimrecPred P := by
    refine pv.and (pall (P := fun i j => ¬ (V j ∧ (U j).1 = (U i).1)) .id ?_)
    exact ((pv.comp snd).and (peq (fst.comp (pu.comp snd)) (fst.comp (pu.comp fst)))).not
  let D i := if P i then (U i).1.2 else i
  have pd : Primrec D := Primrec.ite pp (snd.comp (fst.comp pu)) .id
  have bd (n) : ∑ i ∈ Finset.range n, w (D i) ≤ 8 := by
    let F := (Finset.range n).filter P
    let A i := (U i).1
    have hu : Set.InjOn A F := by
      intro i hi j hj he
      have a := (Finset.mem_filter.mp hi).2
      have b := (Finset.mem_filter.mp hj).2
      exact le_antisymm (le_of_not_gt fun h => a.2 _ h ⟨b.1,he.symm⟩)
        (le_of_not_gt fun h => b.2 _ h ⟨a.1,he⟩)
    have h := bound (F.image A) (by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨_,(Finset.mem_filter.mp hi).2.1⟩)
    rw [Finset.sum_image hu] at h
    calc
      _ ≤ ∑ i ∈ Finset.range n, ((if P i then w (A i).2 else 0) + w i) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : P i <;> simp [D,A,hi,(wp i).le]
      _ ≤ 8 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        unfold F at h
        linarith [geom (Finset.range n)]
  obtain ⟨c,hc⟩ := alloc hk pd (fst.comp (fst.comp pu)) bd
  refine ⟨c,fun a t ht x hx => ?_⟩
  have he : ∃ i, V i ∧ (U i).1 = a := ⟨encode (a,t),by simp only [V,U,num_enc,ht,and_self]⟩
  let i := Nat.find he
  have hi : V i ∧ (U i).1 = a := Nat.find_spec he
  have hp : P i := ⟨hi.1, fun j hj hh => Nat.find_min he hj ⟨hh.1,hh.2.trans hi.2⟩⟩
  have := hc i x (by rw [hi.2]; exact hx)
  simpa only [D,if_pos hp,hi.2] using this

def ok (e : Code) (i : ℕ) (s : W) :=
  ∀ k < i, ∃ j < s.length, ∃ t < s.length, ∃ m < s.length, runs e (k,j) (s.take m) t

def Hit (e : Code) (i : ℕ) (s : W) :=
  ok e i s ∧ ∀ n < s.length, ¬ ok e i (s.take n)

lemma pok (e : Code) : PrimrecPred fun z : ℕ × W => ok e z.1 z.2 := by
  unfold ok
  apply pall fst
  apply pex (list_length.comp (snd.comp fst))
  apply pex (list_length.comp (snd.comp (fst.comp fst)))
  apply pex (list_length.comp (snd.comp (fst.comp (fst.comp fst))))
  exact prun e ((snd.comp (fst.comp (fst.comp fst))).pair (snd.comp (fst.comp fst)))
    (list_take.comp snd (snd.comp (fst.comp (fst.comp (fst.comp fst))))) (snd.comp fst)
lemma phit (e : Code) : PrimrecPred fun z : ℕ × W => Hit e z.1 z.2 := by
  refine (pok e).and ?_
  apply pall (list_length.comp snd)
  exact ((pok e).comp ((fst.comp fst).pair (list_take.comp snd (snd.comp fst)))).not

lemma hpref (e i) : ∀ a ∈ {s | Hit e i s}, ∀ b ∈ {s | Hit e i s}, a ≠ b → ¬ a <+: b := by
  intro a ha b hb hn h
  have hl := h.length_le
  have ht := lt_of_le_of_ne hl (fun he => hn (h.eq_of_length he))
  apply hb.2 _ ht
  obtain ⟨l,rfl⟩ := h
  simpa using ha.1

def level (G : ℕ × ℕ → W) (i : ℕ) := ⋂ k < i, ⋃ j, C (G (k,j))

variable {G : ℕ × ℕ → W} {e : Code}
def Represents (G : ℕ × ℕ → W) (e : Code) :=
  ∀ a b, G a = b ↔ ∃ t, runs e a b t

lemma hit_sub (he : Represents G e) {s i} (hs : Hit e i s) : C s ⊆ level G i := by
  intro x hx
  refine mem_iInter₂.mpr fun k hk => ?_
  obtain ⟨j,_,t,_,m,hm,h⟩ := hs.1 k hk
  apply mem_iUnion.mpr
  refine ⟨j,?_⟩
  rw [(he _ _).mpr ⟨t,h⟩, ← ci hx,itake _ hm.le]
  exact ic _ _

lemma has_hit (he : Represents G e) {x : X} (hx : x ∈ tested G) (i : ℕ) :
    ∃ s, Hit e i s ∧ x ∈ C s := by
  classical
  have aux (i : ℕ) : ∃ n, ∀ b ≥ n, ok e i (initSeg x b) := by
    induction i with
    | zero => exact ⟨0,fun _ _ k h => by omega⟩
    | succ i ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp hx i)
      obtain ⟨t,ht⟩ := (he (i,j) _).mp rfl
      let m := (G (i,j)).length
      refine ⟨n+j+t+m+1, fun b hb k hk => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hl|rfl
      · exact hn b (by omega) k hl
      have l : (initSeg x b).length = b := by simp [initSeg]
      refine ⟨j,by omega,t,by omega,m,by omega,?_⟩
      rw [itake _ (by omega), show initSeg x m = G _ from ci hj]
      exact ht
  obtain ⟨n,hn⟩ := aux i
  have h : ∃ m, ok e i (initSeg x m) := ⟨n,hn n le_rfl⟩
  refine ⟨_,⟨Nat.find_spec h,?_⟩,ic x (Nat.find h)⟩
  intro m hm
  simp only [initSeg,List.length_ofFn] at hm
  exact fun ho => Nat.find_min h hm ((congrArg (ok e i) (itake x hm.le)).mp ho)

lemma hit_weight (e i) (F : Finset W) (hf : ∀ s ∈ F, Hit e i s) :
    ∑ s ∈ F, w s.length ≤ 1 := by
  have := prob
  rw [kraft (hpref e i) F hf]
  exact (measureReal_mono (subset_univ _)).trans (by simp)

def Basic (e : Code) (a : Req) (i : ℕ) := Hit e i a.1 ∧ a.2 = a.1.length + i
lemma pbasic (e) : PrimrecPred fun z : Req × ℕ => Basic e z.1 z.2 :=
  ((phit e).comp (snd.pair (fst.comp fst))).and
    (peq (snd.comp fst) (nat_add.comp (list_length.comp (fst.comp fst)) snd))

lemma basic_bd (e) (F : Finset Req) (hf : ∀ a ∈ F, ∃ i, Basic e a i) :
    ∑ a ∈ F, w a.2 ≤ 6 := by
  let I (a : Req) := a.2 - a.1.length
  have hi (a) (ha : a ∈ F) : Basic e a (I a) := by
    obtain ⟨i,h,h'⟩ := hf a ha
    simpa [I,h'] using (show Basic e a i from ⟨h,h'⟩)
  rw [← Finset.sum_fiberwise_of_maps_to (g := I) (t := F.image I)
    (fun a ha => Finset.mem_image_of_mem _ ha)]
  refine le_trans (b := ∑ i ∈ F.image I, w i) (Finset.sum_le_sum ?_) ((geom _).trans (by norm_num))
  intro i _
  let T := F.filter fun a => I a = i
  have ht (a) (ha : a ∈ T) : Basic e a i := by
    obtain ⟨h,rfl⟩ := Finset.mem_filter.mp ha
    exact hi a h
  have hu : Set.InjOn (fun a : Req => a.1) (↑T : Set Req) := by
    intro a ha b hb he
    change a.1 = b.1 at he
    exact Prod.ext he (by rw [(ht a ha).2,(ht b hb).2,he])
  have hw := hit_weight e i (T.image (fun a : Req => a.1)) (by
    intro s hs
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    exact (ht a ha).1)
  rw [Finset.sum_image hu] at hw
  refine le_trans (b := (∑ a ∈ T, w a.1.length) * w i) ?_ (mul_le_of_le_one_left (wp _).le hw)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a ha => by rw [(ht a ha).2,wa]

open Filter Topology
lemma union_bd {A : Type} [Countable A] {S : Set A} {F : A → Set X} {b : ℝ} (_hb : 0 ≤ b)
    (h : ∀ T : Finset A, ↑T ⊆ S → coin.real (⋃ a ∈ T, F a) ≤ b) :
    coin.real (⋃ a ∈ S, F a) ≤ b := by
  classical
  have := prob
  let L (T : Finset A) := ⋃ a ∈ T.filter (· ∈ S), F a
  have hm : Monotone L := fun T U ht => iUnion₂_mono' fun a ha =>
    ⟨a,Finset.mem_filter.mpr ⟨ht (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩,
      Subset.rfl⟩
  have eq : (⋃ t, L t) = ⋃ a ∈ S, F a := by
    ext x
    simp only [L, mem_iUnion,Finset.mem_filter]
    constructor
    · rintro ⟨t,a,⟨_,ha⟩,hx⟩; exact ⟨a,ha,hx⟩
    · rintro ⟨a,ha,hx⟩; exact ⟨{a},a,⟨by simp,ha⟩,hx⟩
  rw [← eq,measureReal_def]
  apply le_of_tendsto (ENNReal.tendsto_toReal (measure_ne_top coin _)
    |>.comp (tendsto_measure_iUnion_atTop (μ := coin) hm))
  exact Eventually.of_forall fun T => h _ fun a ha => (Finset.mem_filter.mp ha).2

def Valid (f : W →. W) (s p : W) := ∃ a ∈ f p, a.length = N s
def region (f : W →. W) (s : W) := ⋃ p ∈ {p | Valid f s p}, C p
noncomputable def mass (f : W →. W) (s : W) := coin.real (region f s)

lemma mp0 (f s) : 0 ≤ mass f s := measureReal_nonneg

variable {f : W →. W}
lemma valid_dom {s p} (h : Valid f s p) : (f p).Dom := by
  obtain ⟨_,h,_⟩ := h
  exact h.1

lemma vsum (hf : IsMachine f) {s} (F : Finset W) (h : ∀ p ∈ F, Valid f s p) :
    ∑ p ∈ F, w p.length ≤ mass f s := by
  have := prob
  rw [kraft (S := {p | (f p).Dom}) (fun a ha b hb hn => hf.2.1 a b hn ha hb)
    F (fun a ha => valid_dom (h _ ha))]
  exact measureReal_mono (iUnion₂_mono' fun a ha => ⟨a,h _ ha,Subset.rfl⟩)

lemma msum (hf : IsMachine f) (T : Finset W) : ∑ s ∈ T, mass f s ≤ 1 := by
  have := prob
  have dis : (↑T : Set W).PairwiseDisjoint (region f) := by
    intro a _ b _ hn
    apply Set.disjoint_left.mpr
    intro x h g
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp h
    obtain ⟨q,hq,hy⟩ := mem_iUnion₂.mp g
    have ep : p = q := by
      by_contra he
      exact Set.disjoint_left.mp (disj (hf.2.1 _ _ he (valid_dom hp) (valid_dom hq))
        (hf.2.1 _ _ (Ne.symm he) (valid_dom hq) (valid_dom hp))) hx hy
    subst q
    obtain ⟨u,hu,lu⟩ := hp
    obtain ⟨v,hv,lv⟩ := hq
    exact hn (ni (lu.symm.trans ((congrArg List.length (Part.mem_unique hu hv)).trans lv)))
  have meas (s) : MeasurableSet (region f s) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => cm _
  unfold mass
  rw [← measureReal_biUnion_finset dis (fun s _ => meas s)]
  exact (measureReal_mono (subset_univ _)).trans (by simp)

lemma mtail (hf : IsMachine f) {ε : ℝ} (he : 0 < ε) :
    ∃ T : Finset W, ∀ U : Finset W, Disjoint U T → ∑ s ∈ U, mass f s ≤ ε := by
  have h := (summable_of_sum_le (mp0 f) (msum hf)).hasSum
  obtain ⟨T,ht⟩ := (h.eventually (lt_mem_nhds (sub_lt_self _ he))).exists
  refine ⟨T,fun U hu => ?_⟩
  have hb := (summable_of_sum_le (mp0 f) (msum hf)).sum_le_tsum (U ∪ T)
    (fun s _ => mp0 f s)
  rw [Finset.sum_union hu] at hb
  change _ - ε < ∑ s ∈ T, mass f s at ht
  linarith

def Rich (c : Code) (a : Req) (t : ℕ) :=
  let L := num (List W) t.unpair.1
  let b := t.unpair.2
  let q := acc (L.map List.length)
  L.Nodup ∧ q.2 ≤ q.1 * 2^a.2 ∧
  ∀ p ∈ L, ∃ j < b, ∃ k < b, runs c p (num W j) k ∧ (num W j).length = N a.1

lemma prich (c) : PrimrecPred fun z : Req × ℕ => Rich c z.1 z.2 := by
  have pl : Primrec fun z : Req × ℕ => num (List W) z.2.unpair.1 :=
    pnum.comp (fst.comp (unpair.comp snd))
  have pb : Primrec fun z : Req × ℕ => z.2.unpair.2 := snd.comp (unpair.comp snd)
  have pq := pacc.comp (list_map pl (list_length.comp snd).to₂)
  unfold Rich
  dsimp only
  refine (pnodup.comp pl).and ((ple (snd.comp pq)
    (nat_mul.comp (fst.comp pq) (ppow.comp (const 2) (snd.comp fst)))).and ?_)
  apply plist pl
  apply pex (pb.comp fst)
  apply pex (pb.comp (fst.comp fst))
  exact (prun c (snd.comp (fst.comp fst)) (pnum.comp (snd.comp fst)) snd).and
    (peq (list_length.comp (pnum.comp (snd.comp fst)))
      (pn.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))))

lemma weight_iff (L : List W) (d : ℕ) :
    (acc (L.map List.length)).2 ≤ (acc (L.map List.length)).1 * 2^d ↔
      w d ≤ (L.map (fun p => w p.length)).sum := by
  have h := (accval (L.map List.length)).1
  rw [← show ((L.map List.length).map w) = L.map (fun p => w p.length) from List.map_map,
    ← (accval _).2]
  unfold w
  rw [inv_pow, ← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_cast

def Codes (f : W →. W) (c : Code) := ∀ p a, a ∈ f p ↔ ∃ k, runs c p a k

variable {c : Code}
lemma rich_le (hf : IsMachine f) (hc : Codes f c) {a t} (h : Rich c a t) :
    w a.2 ≤ mass f a.1 := by
  let L := num (List W) t.unpair.1
  have hL : L.Nodup := h.1
  refine ((weight_iff L a.2).mp h.2.1).trans ?_
  rw [← List.sum_toFinset _ hL]
  apply vsum hf
  intro p hp
  obtain ⟨j,_,k,_,hr,hl⟩ := h.2.2 p (List.mem_toFinset.mp hp)
  exact ⟨_,(hc _ _).mpr ⟨k,hr⟩,hl⟩

lemma rich_ex (hf : IsMachine f) (hc : Codes f c) {s d} (h : w d < mass f s) :
    ∃ t, Rich c (s,d) t := by
  classical
  by_contra ht
  apply (not_le.mpr h)
  apply union_bd (wp d).le
  intro F hF
  rw [← kraft (S := {p | (f p).Dom}) (fun a ha b hb hn => hf.2.1 a b hn ha hb)
    F (fun a ha => valid_dom (hF ha))]
  by_contra! hsum
  have hx : ∀ p ∈ F, ∃ j k, runs c p (num W j) k ∧ (num W j).length = N s := by
    intro p hp
    obtain ⟨u,hu,hl⟩ := hF hp
    obtain ⟨k,hk⟩ := (hc _ _).mp hu
    exact ⟨encode u,k,by rw [num_enc]; exact ⟨hk,hl⟩⟩
  choose! j k hj using hx
  let b := F.sup j + F.sup k + 1
  apply ht
  refine ⟨Nat.pair (encode F.toList) b, ?_⟩
  unfold Rich
  rw [Nat.unpair_pair,num_enc]
  refine ⟨F.nodup_toList,(weight_iff _ _).mpr ?_,?_⟩
  · rw [← List.sum_toFinset _ F.nodup_toList, Finset.toList_toFinset]
    exact hsum.le
  · intro p hp
    have hm := Finset.mem_toList.mp hp
    have h1 := Finset.le_sup (f := j) hm
    have h2 := Finset.le_sup (f := k) hm
    refine ⟨j p,?_,k p,?_,hj p hm⟩ <;> dsimp [b] <;> omega

lemma rich_bd (hf : IsMachine f) (hc : Codes f c) (F : Finset Req)
    (hF : ∀ a ∈ F, ∃ t, Rich c a t) : ∑ a ∈ F, w a.2 ≤ 6 := by
  let I (a : Req) := a.1
  rw [← Finset.sum_fiberwise_of_maps_to (g := I) (t := F.image I)
    (fun a ha => Finset.mem_image_of_mem _ ha)]
  refine le_trans (b := ∑ s ∈ F.image I, mass f s * 2) (Finset.sum_le_sum ?_) ?_
  · intro s hs
    let T := F.filter fun a => I a = s
    have hn : T.Nonempty := by
      obtain ⟨a,ha,hh⟩ := Finset.mem_image.mp hs
      exact ⟨a,Finset.mem_filter.mpr ⟨ha,hh⟩⟩
    obtain ⟨a,ha,hm⟩ := Finset.exists_min_image T Prod.snd hn
    have h (b) (hb : b ∈ T) : b.1 = s := (Finset.mem_filter.mp hb).2
    obtain ⟨t,ht⟩ := hF a (Finset.mem_filter.mp ha).1
    have le := rich_le hf hc ht
    rw [h a ha] at le
    let J (b : Req) := b.2 - a.2
    have hu : Set.InjOn J T := by
      intro b hb d hd he
      refine Prod.ext ((h b hb).trans (h d hd).symm) ?_
      have hb' := hm b hb
      have hd' := hm d hd
      unfold J at he
      omega
    have hw := geom (T.image J)
    rw [Finset.sum_image hu] at hw
    refine le_trans (b := w a.2 * ∑ b ∈ T, w (J b)) ?_ (mul_le_mul le hw
      (Finset.sum_nonneg fun _ _ => (wp _).le) (mp0 _ _))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b hb => by rw [← wa,show a.2 + J b = b.2 from Nat.add_sub_of_le (hm b hb)]
  · rw [← Finset.sum_mul]
    linarith [msum hf (F.image I)]

def Cheap (f : W →. W) (D : ℕ) (s : W) (d : ℕ) :=
  ⋃ p ∈ {p | Valid f s p ∧ p.length + s.length ≤ N s + d + D},
    ⋃ a ∈ f p, C a

lemma cheap_bd (hf : IsMachine f) (D s d) :
    coin.real (Cheap f D s d) ≤ mass f s * w s.length / (w d * w D) := by
  have := prob
  apply union_bd (div_nonneg (mul_nonneg (mp0 _ _) (wp _).le) (mul_pos (wp _) (wp _)).le)
  intro F hF
  apply le_trans (measureReal_biUnion_finset_le F _)
  rw [le_div_iff₀ (mul_pos (wp _) (wp _))]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (vsum hf F (fun a ha => (hF ha).1)) (wp _).le)
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨⟨a,ha,hl⟩,hb⟩ := hF hp
  have hsub : (⋃ b ∈ f p, C b) ⊆ C a := by
    intro x hx
    obtain ⟨b,hb,hx⟩ := mem_iUnion₂.mp hx
    rwa [Part.mem_unique hb ha] at hx
  apply le_trans (mul_le_mul_of_nonneg_right (measureReal_mono hsub)
    (mul_pos (wp d) (wp D)).le)
  rw [cw,hl,← wa,← wa,← wa,← Nat.add_assoc]
  exact wm hb

lemma cheap0 (hf : IsMachine f) (D s i) :
    coin.real (Cheap f D s (s.length+i)) ≤ mass f s / (w i * w D) := by
  apply (cheap_bd hf _ _ _).trans
  rw [wa]
  have h := wp s.length
  have h1 := wp i
  have h2 := wp D
  apply le_of_eq
  field_simp

lemma mass_pos (hf : IsMachine f) (s : W) : 0 < mass f s := by
  obtain ⟨p,hp⟩ := hf.2.2 (initSeg (fun _ => false) (N s))
  have hs : Valid f s p := ⟨_,hp,by simp [initSeg]⟩
  have := vsum hf (s := s) {p} (by simpa using hs)
  simpa using lt_of_lt_of_le (show 0 < ∑ q ∈ ({p} : Finset W), w q.length by
    simpa using wp p.length) this

lemma good (hf : IsMachine f) (hc : Codes f c) (D s) :
    ∃ d t, Rich c (s,d) t ∧ coin.real (Cheap f D s d) ≤ w s.length * (2 / w D) := by
  classical
  have ex : ∃ n, w n < mass f s :=
    exists_pow_lt_of_lt_one (mass_pos hf s) (by norm_num)
  let d := Nat.find ex
  have hd : w d < mass f s := Nat.find_spec ex
  have h : mass f s ≤ 2 * w d := by
    cases he : d with
    | zero =>
      have hh := msum hf {s}
      simp at hh
      norm_num [w]
      linarith
    | succ n =>
      have hn := not_lt.mp (Nat.find_min ex (show n < Nat.find ex by change n < d; omega))
      rwa [wa,show w 1 = 1/2 by norm_num [w], show 2 * (w n * (1/2)) = w n by ring]
  obtain ⟨t,ht⟩ := rich_ex hf hc hd
  refine ⟨d,t,ht,(cheap_bd hf _ _ _).trans ?_⟩
  rw [div_le_iff₀ (mul_pos (wp _) (wp _))]
  apply le_trans (mul_le_mul_of_nonneg_right h (wp s.length).le)
  apply le_of_eq
  have := wp D
  field_simp

def AllRows (P : A → B → Prop) (o : B → W) : Set X :=
  {x | ∀ a, ∃ b, P a b ∧ x ∈ C (o b)}

lemma escapes [Inhabited A] [Inhabited B] {P : A → B → Prop} {o : B → W}
    (hp : PrimrecPred fun z : A × B => P z.1 z.2) (ho : Primrec o)
    (hz : coin (AllRows P o) = 0) {x : X} (hx : WeaklyTwoRandom x) :
    x ∉ AllRows P o := by
  classical
  intro h
  let Q (a : A) (n : ℕ) := P a (num B n)
  have he : ∀ a, ∃ n, Q a n := by
    intro a
    obtain ⟨b,hb,_⟩ := h a
    exact ⟨encode b, by simpa only [Q,num_enc] using hb⟩
  have pm : Computable fun a => Nat.find (he a) :=
    Computable.find (P := Q) (hp.comp (fst.pair (pnum.comp snd))).computablePred he
  let H (z : ℕ × ℕ) := if P (num A z.1) (num B z.2) then o (num B z.2)
    else o (num B (Nat.find (he (num A z.1))))
  have ph : Computable H := by
    have e := hp.comp ((pnum.comp fst).pair (pnum.comp snd))
    exact (e.decide.to_comp.cond (ho.comp (pnum.comp snd)).to_comp
      (ho.to_comp.comp (pnum.to_comp.comp (pm.comp (pnum.comp fst).to_comp)))).of_eq
      (fun z => by simp [H,Bool.cond_decide])
  have sub : tested H ⊆ AllRows P o := by
    intro y hy a
    obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp hy (encode a))
    change y ∈ C (H (encode a,n)) at hn
    simp only [H,num_enc] at hn
    split at hn
    · exact ⟨_,by assumption,hn⟩
    · exact ⟨_,Nat.find_spec (he a),hn⟩
  apply hx H ph (measure_mono_null sub hz)
  refine mem_iInter.mpr fun i => mem_iUnion.mpr ?_
  obtain ⟨b,hb,hx⟩ := h (num A i)
  exact ⟨encode b,by simpa only [H,num_enc,if_pos hb] using hx⟩

abbrev Row := ℕ × List (Req × ℕ)
abbrev Col := W × W × W × ℕ
def Check (c : Code) (D : ℕ) (s p : W) (r : Req × ℕ) :=
  ¬ (r.1.1 = s ∧ Rich c r.1 r.2) ∨ p.length + s.length ≤ N s + r.1.2 + D

def Pass (e c : Code) (D : ℕ) (z : Row) (b : Col) :=
  Hit e z.1 b.1 ∧ runs c b.2.1 b.2.2.1 b.2.2.2 ∧ b.2.2.1.length = N b.1 ∧
  b.2.1.length + b.1.length ≤ N b.1 + (b.1.length + z.1) + D ∧
  ∀ r ∈ z.2, Check c D b.1 b.2.1 r
def out (b : Col) := b.2.2.1

lemma ppass (e c D) : PrimrecPred fun z : Row × Col => Pass e c D z.1 z.2 := by
  have i : Primrec fun z : Row × Col => z.1.1 := fst.comp fst
  have s : Primrec fun z : Row × Col => z.2.1 := fst.comp snd
  have p : Primrec fun z : Row × Col => z.2.2.1 := fst.comp (snd.comp snd)
  have a : Primrec fun z : Row × Col => z.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have g := nat_add.comp (list_length.comp p) (list_length.comp s)
  refine ((phit e).comp (i.pair s)).and ((prun c p a (snd.comp (snd.comp
    (snd.comp snd)))).and ((peq (list_length.comp a) (pn.comp s)).and
    ((ple g (nat_add.comp (nat_add.comp (pn.comp s)
      (nat_add.comp (list_length.comp s) i)) (const D))).and ?_)))
  apply plist (snd.comp fst)
  exact (((peq (fst.comp (fst.comp snd)) (s.comp fst)).and ((prich c).comp snd)).not).or
    (ple (g.comp fst) (nat_add.comp (nat_add.comp (pn.comp (s.comp fst))
      (snd.comp (fst.comp snd))) (const D)))

lemma row_bd (hf : IsMachine f) (hc : Codes f c) (he : Represents G e) (D i : ℕ) :
    coin.real (AllRows (Pass e c D) out) ≤ coin.real (level G i) * (2 / w D) := by
  classical
  have := prob
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨T,ht⟩ := mtail hf (mul_pos hε (mul_pos (wp i) (wp D)))
  choose d t hr hb using good hf hc D
  let L : List (Req × ℕ) := T.toList.map (fun s => ((s,d s),t s))
  let F := T.filter (Hit e i)
  let U := ⋃ s ∈ F, Cheap f D s (d s)
  let V := ⋃ s ∈ {s | s ∉ T}, Cheap f D s (s.length+i)
  have sub : AllRows (Pass e c D) out ⊆ U ∪ V := by
    intro x hx
    obtain ⟨⟨s,p,a,k⟩,⟨hs,hp,ha,h0,hL⟩,hx⟩ := hx (i,L)
    have hpa := (hc p a).mpr ⟨k,hp⟩
    have hv : Valid f s p := ⟨a,hpa,ha⟩
    by_cases h : s ∈ T
    · have hmem : ((s,d s),t s) ∈ L :=
        List.mem_map.mpr ⟨s,Finset.mem_toList.mpr h,rfl⟩
      have hh := (hL _ hmem).resolve_left (not_not.mpr ⟨rfl,hr s⟩)
      exact Or.inl (mem_iUnion₂.mpr ⟨s, Finset.mem_filter.mpr ⟨h,hs⟩,
        mem_iUnion₂.mpr ⟨p,⟨hv,hh⟩,mem_iUnion₂.mpr ⟨a,hpa,hx⟩⟩⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨s,h,mem_iUnion₂.mpr
        ⟨p,⟨hv,h0⟩,mem_iUnion₂.mpr ⟨a,hpa,hx⟩⟩⟩)
  apply (measureReal_mono sub).trans
  apply (measureReal_union_le U V).trans
  apply add_le_add
  · apply (measureReal_biUnion_finset_le F _).trans
    apply (Finset.sum_le_sum (s := F) (fun s _ => hb s)).trans
    rw [← Finset.sum_mul,kraft (hpref e i) F (fun a ha => (Finset.mem_filter.mp ha).2)]
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (by norm_num) (wp D).le)
    exact measureReal_mono (iUnion₂_subset fun s hs => hit_sub he (Finset.mem_filter.mp hs).2)
  · apply union_bd hε.le
    intro A ha
    apply (measureReal_biUnion_finset_le A _).trans
    apply (Finset.sum_le_sum (s := A) (fun s _ => cheap0 hf D s i)).trans
    rw [← Finset.sum_div, div_le_iff₀ (mul_pos (wp _) (wp _))]
    exact ht A (Finset.disjoint_left.mpr fun s hs => ha hs)

lemma row_null (hf : IsMachine f) (hc : Codes f c) (he : Represents G e)
    (hz : coin (tested G) = 0) (D) : coin (AllRows (Pass e c D) out) = 0 := by
  have := prob
  have hm : Antitone (level G) := by
    intro i j hij x hx
    exact mem_iInter₂.mpr fun k hk => mem_iInter₂.mp hx k (lt_of_lt_of_le hk hij)
  have hm' : ∀ i, MeasurableSet (level G i) := fun i =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun _ => cm _
  have eq : (⋂ i, level G i) = tested G := by
    ext x
    constructor
    · exact fun h => mem_iInter.mpr fun k =>
        mem_iInter₂.mp (mem_iInter.mp h (k+1)) k (Nat.lt_succ_self _)
    · exact fun h => mem_iInter.mpr fun i => mem_iInter₂.mpr fun k _ => mem_iInter.mp h k
  have hh := tendsto_measure_iInter_atTop (μ := coin) (fun i => (hm' i).nullMeasurableSet)
    hm ⟨0,measure_ne_top coin _⟩
  rw [eq,hz] at hh
  have hx := ((ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hh).mul_const (2 / w D)
  apply (measureReal_eq_zero_iff (measure_ne_top coin _)).mp
  refine le_antisymm ?_ measureReal_nonneg
  have hw := ge_of_tendsto hx (Eventually.of_forall (row_bd hf hc he D))
  simpa using hw

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_weak_2_random_upward_closed.main := by
  intro K hk x y hx hxy G hG hz hy
  obtain ⟨b,hb⟩ := hxy
  obtain ⟨f,hf,hK⟩ := hk.1
  obtain ⟨c,hc⟩ := getcode hf.1
  obtain ⟨e,he⟩ := getcode hG.partrec
  have eg : Represents G e := by
    intro a u
    rw [← he]
    simp [eq_comm]
  obtain ⟨r,hr⟩ := kc hk (R := Basic e) (pbasic e) (basic_bd e)
  obtain ⟨q,hq⟩ := kc hk (R := Rich c) (prich c) (rich_bd hf hc)
  let D := r + q + b
  apply escapes (P := Pass e c D) (o := out) (ppass e c D)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (row_null hf hc eg hz D) hx
  intro z
  obtain ⟨s,hs,hy'⟩ := has_hit eg hy z.1
  let a := initSeg x (N s)
  have hn : {l | ∃ p : W, p.length = l ∧ a ∈ f p}.Nonempty := by
    obtain ⟨p,hp⟩ := hf.2.2 a
    exact ⟨_,p,rfl,hp⟩
  obtain ⟨p,hp,ha⟩ := Nat.sInf_mem hn
  have ep : p.length = K a := by rw [hK]; exact hp
  obtain ⟨t,ht⟩ := (hc p a).mp ha
  have le : p.length ≤ K (initSeg y (N s)) + b := ep.trans_le (hb _)
  refine ⟨(s,p,a,t),⟨hs,ht,by simp [a, initSeg],?_,?_⟩,ic x _⟩
  · have h := hr (s,s.length+z.1) z.1 ⟨hs,rfl⟩ y hy'
    dsimp only [D] at h ⊢
    omega
  · rintro ⟨⟨u,d⟩,k⟩ _
    unfold Check
    simp only
    by_cases h : u = s ∧ Rich c (u,d) k
    · obtain ⟨rfl,hu⟩ := h
      right
      have hh := hq (u,d) k hu y hy'
      dsimp only [D] at hh ⊢
      omega
    · exact Or.inl h
