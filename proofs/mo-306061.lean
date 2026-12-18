import OMAStatements.S_mo_306061

namespace OMA.CellTest
open S_mo_306061
open scoped BigOperators
abbrev rd (L : List ℕ) (i : ℕ) := L.getD i 0
abbrev sz (L : List ℕ) := rd L 0
abbrev dim (L : List ℕ) := rd L 1
abbrev az (L : List ℕ) := rd L 2
abbrev ao (L : List ℕ) := rd L 3
abbrev fa (L : List ℕ) (x y : ℕ) := rd L (4 + (x * sz L + y))
abbrev fm (L : List ℕ) (x y : ℕ) := rd L (4 + sz L * sz L + (x * sz L + y))
abbrev mc (L : List ℕ) (i j k : ℕ) := rd L (4 + sz L * sz L + sz L * sz L + ((i * dim L + j) * dim L + k))
def digit (b x i : ℕ) := x / b ^ i % b
abbrev cardV (L : List ℕ) := sz L ^ dim L
abbrev coord (L : List ℕ) := digit (sz L)
def fold (L : List ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := n.rec (az L) (fun i s => fa L s (f i))
def va (L : List ℕ) (x y z : ℕ) : Prop := ∀ k < dim L, coord L z k = fa L (coord L x k) (coord L y k)
def vs (L : List ℕ) (a x z : ℕ) : Prop := ∀ k < dim L, coord L z k = fm L a (coord L x k)
def vm (L : List ℕ) (x y z : ℕ) : Prop :=
  ∀ k < dim L, coord L z k = fold L (fun i =>
    fold L (fun j => fm L (fm L (coord L x i) (coord L y j)) (mc L i j k)) (dim L)) (dim L)
def vu (L : List ℕ) (p x : ℕ) : Prop := ∀ k < dim L, coord L x k = if k = p then ao L else az L
abbrev J {l : ℕ} (m : Fin l → ℕ) := Σ i : Fin l, Fin (m i) × Fin (m i)

def shape (n l : ℕ) (m : ℕ → ℕ) (o : ℕ → ℕ → Prop) (I : ℕ → ℕ → ℕ → ℕ) : Prop :=
  (∀ i < l, 0 < m i ∧ m i ≤ n) ∧ (∀ i < l, o i i) ∧
  (∀ i < l, ∀ j < l, o i j → o j i → i = j) ∧
  (∀ i < l, ∀ j < l, ∀ k < l, o i j → o j k → o i k) ∧
  (∀ i < l, ∀ s < m i, ∀ t < m i, I i s t < n) ∧
  (∀ i < l, ∀ s < m i, ∀ t < m i, ∀ j < l, ∀ u < m j, ∀ v < m j,
    I i s t = I j u v → i = j ∧ s = u ∧ t = v) ∧
  (∀ k < n, ∃ i < l, ∃ s < m i, ∃ t < m i, I i s t = k)
def goodLin (L : List ℕ) (F : ℕ → ℕ) : Prop :=
  (∀ x < cardV L, ∀ y < cardV L, ∀ z < cardV L, va L x y z → va L (F x) (F y) (F z)) ∧
  (∀ a < sz L, ∀ x < cardV L, ∀ z < cardV L, vs L a x z → vs L a (F x) (F z))
def goodStar (L : List ℕ) (G : ℕ → ℕ) : Prop :=
  goodLin L G ∧ (∀ x < cardV L, G (G x) = x) ∧
  (∀ x < cardV L, ∀ y < cardV L, ∀ z < cardV L, vm L x y z → vm L (G y) (G x) (G z))
def goodBasis (L : List ℕ) (F : ℕ → ℕ) : Prop :=
  goodLin L F ∧ (∀ x < cardV L, ∀ y < cardV L, F x = F y → x = y)
def goodSwap (L : List ℕ) (l : ℕ) (m : ℕ → ℕ) (I : ℕ → ℕ → ℕ → ℕ) (F G : ℕ → ℕ) : Prop :=
  ∀ i < l, ∀ s < m i, ∀ t < m i, ∀ x < cardV L, vu L (I i s t) (F x) → vu L (I i t s) (F (G x))
def goodCell (L : List ℕ) (l : ℕ) (m : ℕ → ℕ) (o : ℕ → ℕ → Prop) (I : ℕ → ℕ → ℕ → ℕ) (F : ℕ → ℕ) : Prop :=
  ∀ a < cardV L, ∀ i < l, ∀ s < m i, ∃ r < cardV L, ∀ t < m i,
    ∀ x < cardV L, vu L (I i s t) (F x) → ∀ y < cardV L, vm L a x y →
    ∀ k < dim L, (¬ ∃ j < l, ∃ u < m j, ∃ v < m j, (o j i ∧ j ≠ i) ∧ I j u v = k) →
    coord L (F y) k = fold L (fun u => if I i u t = k then coord L r u else az L) (m i)
def scan (L : List ℕ) : Prop :=
  let n := dim L
  let N := cardV L
  ∃ l < n+1, ∃ c < (n+1)^n, ∃ d < 2^(n*n), ∃ v < n^(n*n*n), ∃ f < N^N, ∃ g < N^N,
    let m := digit (n+1) c
    let o := fun i j => digit 2 d (i*n+j) = 1
    let I := fun i s t => digit n v ((i*n+s)*n+t)
    let F := digit N f
    let G := digit N g
    shape n l m o I ∧ goodBasis L F ∧ goodStar L G ∧ goodSwap L l m I F G ∧ goodCell L l m o I F

theorem pall {α : Type*} [Primcodable α] {b : α → ℕ} {p : α → ℕ → Prop}
    (hb : Primrec b) (hp : PrimrecPred (fun x : α × ℕ => p x.1 x.2)) :
    PrimrecPred (fun a => ∀ i < b a, p a i) := by
  have hs : PrimrecRel (fun (i : ℕ) (a : α) => p a i) := hp.comp (Primrec.snd.pair Primrec.fst)
  exact hs.forall_mem_list.comp (Primrec.list_range.comp hb) Primrec.id |>.of_eq (by simp)
theorem pex {α : Type*} [Primcodable α] {b : α → ℕ} {p : α → ℕ → Prop}
    (hb : Primrec b) (hp : PrimrecPred (fun x : α × ℕ => p x.1 x.2)) :
    PrimrecPred (fun a => ∃ i < b a, p a i) := by
  have hs : PrimrecRel (fun (i : ℕ) (a : α) => p a i) := hp.comp (Primrec.snd.pair Primrec.fst)
  exact hs.exists_mem_list.comp (Primrec.list_range.comp hb) Primrec.id |>.of_eq (by simp)
theorem pimp {α : Type*} [Primcodable α] {p r : α → Prop}
    (hp : PrimrecPred p) (hr : PrimrecPred r) : PrimrecPred (fun a => p a → r a) := by
  exact (hp.not.or hr).of_eq (by classical simp [imp_iff_not_or])
theorem p_ite {α : Type*} [Primcodable α] {f g : α → ℕ} {x y : α → ℕ}
    (hx : Primrec x) (hy : Primrec y) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => if x a = y a then f a else g a) := Primrec.ite (Primrec.eq.comp hx hy) hf hg
theorem pid {α : Type*} [Primcodable α] : Primrec (fun a : α => a) := Primrec.id
theorem padd : Primrec₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add
theorem pmul : Primrec₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul
theorem ppow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
theorem pdigit {α : Type*} [Primcodable α] {b x i : α → ℕ}
    (hb : Primrec b) (hx : Primrec x) (hi : Primrec i) : Primrec (fun a => digit (b a) (x a) (i a)) :=
  Primrec.nat_mod.comp (Primrec.nat_div.comp hx (ppow.comp hb hi)) hb
theorem p_fold {α : Type*} [Primcodable α] {L : α → List ℕ} {f : α → ℕ → ℕ} {n : α → ℕ}
    (hL : Primrec L) (hf : Primrec₂ f) (hn : Primrec n) :
    Primrec (fun a => fold (L a) (f a) (n a)) := by
  have hrd := Primrec.list_getD (0 : ℕ)
  refine Primrec.nat_rec' (g := fun a => az (L a))
    (h := fun a p => fa (L a) p.2 (f a p.1)) hn (hrd.comp hL (Primrec.const 2)) ?_
  exact hrd.comp (hL.comp Primrec.fst) (padd.comp (Primrec.const 4)
    (padd.comp (pmul.comp (Primrec.snd.comp Primrec.snd)
      (hrd.comp (hL.comp Primrec.fst) (Primrec.const 0))) (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4000 in
theorem pscan : PrimrecPred scan := by
  unfold scan shape goodBasis goodStar goodLin goodSwap goodCell va vs vm vu
  dsimp only [fa, fm, mc, coord, sz, dim, cardV, az, ao, rd]
  repeat' with_reducible first
    | apply pall
    | apply pex
    | apply PrimrecPred.and
    | apply PrimrecPred.not
    | apply pimp
    | apply Primrec.eq.comp
    | apply Primrec.nat_le.comp
    | apply Primrec.nat_lt.comp
    | apply p_ite
    | apply p_fold
    | apply pdigit
    | apply padd.comp
    | apply pmul.comp
    | apply ppow.comp
    | apply (Primrec.list_getD 0).comp
    | exact pid
    | exact Primrec.fst
    | exact Primrec.snd
    | apply Primrec.fst.comp
    | apply Primrec.snd.comp
    | exact Primrec.const _
    | unfold Primrec₂

theorem allC {α : Type*} {n : ℕ} (E : α ≃ Fin n) (P : ℕ → Prop) :
    (∀ i < n, P i) ↔ ∀ a : α, P (E a).val := by
  constructor
  · exact fun h a => h _ (E a).isLt
  · intro h i hi
    simpa using h (E.symm ⟨i,hi⟩)
theorem exC {α : Type*} {n : ℕ} (E : α ≃ Fin n) (P : ℕ → Prop) :
    (∃ i < n, P i) ↔ ∃ a : α, P (E a).val := by
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨E.symm ⟨i, hi⟩, by simpa⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, (E a).isLt, ha⟩
theorem allF {n : ℕ} (P : ℕ → Prop) : (∀ i < n, P i) ↔ ∀ a : Fin n, P a.val := allC (Equiv.refl _) _
theorem exF {n : ℕ} (P : ℕ → Prop) : (∃ i < n, P i) ↔ ∃ a : Fin n, P a.val := exC (Equiv.refl _) _

theorem shape_iff (n l : ℕ) (m : ℕ → ℕ) (o : ℕ → ℕ → Prop) (I : ℕ → ℕ → ℕ → ℕ) :
    shape n l m o I ↔ (∀ i : Fin l, 0 < m i ∧ m i ≤ n) ∧
    ∃ (ord : PartialOrder (Fin l)) (E : J (fun i : Fin l => m i) ≃ Fin n),
      (∀ i j : Fin l, @LE.le _ ord.toLE i j ↔ o i j) ∧ (∀ p, (E p).val = I p.1 p.2.1 p.2.2) := by
  classical
  simp only [shape, allF, exF]
  constructor
  · rintro ⟨hm, hr, ha, ht, hR, hI, hS⟩
    let ord : PartialOrder (Fin l) :=
      { le := fun i j => o i j
        lt := fun i j => o i j ∧ ¬o j i
        lt_iff_le_not_ge := fun _ _ => Iff.rfl
        le_refl := hr
        le_trans := fun i j k => ht i j k
        le_antisymm := fun i j h h' => Fin.ext (ha i j h h') }
    let f : J (fun i : Fin l => m i) → Fin n := fun p => ⟨I p.1 p.2.1 p.2.2, hR p.1 p.2.1 p.2.2⟩
    have hbij : Function.Bijective f := by
      constructor
      · rintro ⟨i,s,t⟩ ⟨j,u,v⟩ hh
        obtain ⟨hij, hsu, htv⟩ := hI i s t j u v (congrArg Fin.val hh)
        have he := Fin.ext hij
        subst j
        obtain rfl := Fin.ext hsu
        obtain rfl := Fin.ext htv
        rfl
      · intro k
        obtain ⟨i,s,t,h⟩ := hS k
        exact ⟨⟨i,s,t⟩, Fin.ext h⟩
    exact ⟨hm, ord, Equiv.ofBijective f hbij, fun _ _ => Iff.rfl, fun _ => rfl⟩
  · rintro ⟨hm, ord, E, ho, hE⟩
    refine ⟨hm, fun i => (ho i i).mp (@le_refl _ ord.toPreorder i), ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij hji
      exact congrArg Fin.val (@le_antisymm _ ord _ _ ((ho i j).mpr hij) ((ho j i).mpr hji))
    · intro i j k hij hjk
      exact (ho i k).mp (@le_trans _ ord.toPreorder _ _ _ ((ho i j).mpr hij) ((ho j k).mpr hjk))
    · intro i s t
      rw [← hE ⟨i,s,t⟩]
      exact (E _).isLt
    · intro i s t j u v h
      have he : (⟨i,s,t⟩ : J (fun i : Fin l => m i)) = ⟨j,u,v⟩ := by
        apply E.injective
        apply Fin.ext
        simpa only [hE] using h
      cases he
      exact ⟨rfl,rfl,rfl⟩
    · intro k
      obtain ⟨⟨i,s,t⟩,h⟩ := E.surjective k
      exact ⟨i,s,t,(hE _).symm.trans (congrArg Fin.val h)⟩

theorem tab1 {n b : ℕ} (f : Fin n → Fin b) : ∃ c < b^n, ∀ i : Fin n, digit b c i = (f i).val := by
  refine ⟨(finFunctionFinEquiv f).val, (finFunctionFinEquiv f).isLt, fun i => ?_⟩
  change (finFunctionFinEquiv.symm (finFunctionFinEquiv f) i).val = _
  rw [Equiv.symm_apply_apply]
theorem tab2 {n b : ℕ} (f : Fin n → Fin n → Fin b) :
    ∃ c < b^(n*n), ∀ i j : Fin n, digit b c (i.val*n+j.val) = (f i j).val := by
  obtain ⟨c,hc,hh⟩ := tab1 (fun p : Fin (n*n) => f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
  refine ⟨c,hc,fun i j => ?_⟩
  simpa only [finProdFinEquiv_apply_val, Equiv.symm_apply_apply, Nat.mul_comm, Nat.add_comm] using hh (finProdFinEquiv (i,j))
theorem tab3 {n b : ℕ} (f : Fin n → Fin n → Fin n → Fin b) :
    ∃ c < b^(n*n*n), ∀ i j k : Fin n, digit b c ((i.val*n+j.val)*n+k.val) = (f i j k).val := by
  let E : ((Fin n × Fin n) × Fin n) ≃ Fin (n*n*n) := (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv
  obtain ⟨c,hc,hh⟩ := tab1 (fun p : Fin (n*n*n) => f (E.symm p).1.1 (E.symm p).1.2 (E.symm p).2)
  refine ⟨c,hc,fun i j k => ?_⟩
  have h : (E ((i,j),k)).val = (i.val*n+j.val)*n+k.val := by
    change (finProdFinEquiv (finProdFinEquiv (i,j), k)).val = _
    simp only [finProdFinEquiv_apply_val]
    ring
  simpa only [Equiv.symm_apply_apply,h] using hh (E ((i,j),k))
theorem shape_tab {n l : ℕ} {m : ℕ → ℕ} (hl : l ≤ n) (hm : ∀ i : Fin l, m i ≤ n)
    (ord : PartialOrder (Fin l)) (E : J (fun i : Fin l => m i) ≃ Fin n) :
    (∃ d < 2^(n*n), ∀ i j : Fin l, @LE.le _ ord.toLE i j ↔ digit 2 d (i.val*n+j.val) = 1) ∧
    (∃ v < n^(n*n*n), ∀ p, (E p).val = digit n v ((p.1.val*n+p.2.1.val)*n+p.2.2.val)) := by
  classical
  let od (i j : Fin n) : Fin 2 := if hi : i.val < l then if hj : j.val < l then
      if @LE.le _ ord.toLE ⟨i.val,hi⟩ ⟨j.val,hj⟩ then 1 else 0 else 0 else 0
  let idt (i s t : Fin n) : Fin n := if hi : i.val < l then
    if hs : s.val < m i.val then if ht : t.val < m i.val then E ⟨⟨i.val,hi⟩,⟨s.val,hs⟩,⟨t.val,ht⟩⟩ else i else i else i
  obtain ⟨d,hd,dd⟩ := tab2 od
  obtain ⟨v,hv,dv⟩ := tab3 idt
  refine ⟨⟨d,hd,?_⟩, ⟨v,hv,?_⟩⟩
  · intro i j
    rw [← Fin.val_castLE hl i, ← Fin.val_castLE hl j, dd]
    by_cases h : @LE.le _ ord.toLE i j <;> simp [od, i.isLt, j.isLt, h]
  · rintro ⟨i,s,t⟩
    have h := dv (i.castLE hl) (s.castLE (hm i)) (t.castLE (hm i))
    simpa [idt, i.isLt, s.isLt, t.isLt] using h.symm

theorem get_append_l (a b : List ℕ) (i : ℕ) (h : i < a.length) : rd (a ++ b) i = rd a i := by
  simp [rd, List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
theorem get_append_r (a b : List ℕ) (i : ℕ) : rd (a ++ b) (a.length + i) = rd b i := by
  simp [rd, List.getD_eq_getElem?_getD, List.getElem?_append_right]
theorem flat_ofFn {a b : ℕ} (f : Fin a → Fin b → ℕ) :
    (List.ofFn (fun i => List.ofFn (f i))).flatten =
      List.ofFn (fun p : Fin (a*b) => f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have he (h : i.val*b+j.val < a*b) : (⟨i.val*b+j.val, h⟩ : Fin (a*b)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    simp [Nat.mul_comm, Nat.add_comm]
  rw [he _, Equiv.symm_apply_apply]
theorem get_ofFn_fin {a : ℕ} (f : Fin a → ℕ) (p : Fin a) : rd (List.ofFn f) p.val = f p := by
  have hh : p.val < (List.ofFn f).length := by simp
  rw [rd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]
  simp
theorem flat_get {a b : ℕ} (f : Fin a → Fin b → ℕ) (i : Fin a) (j : Fin b) :
    rd (List.ofFn (fun i => List.ofFn (f i))).flatten (i.val*b+j.val) = f i j := by
  rw [flat_ofFn]
  let p := finProdFinEquiv (i,j)
  have hp : p.val = i.val*b+j.val := by simp [p, Nat.mul_comm, Nat.add_comm]
  rw [← hp, get_ofFn_fin]
  simp [p]
theorem rd_add {q : ℕ} (f g : Fin q → Fin q → ℕ) (H T : List ℕ) (i j : Fin q) :
    rd (H ++ (List.ofFn fun i => List.ofFn (f i)).flatten ++ (List.ofFn fun i => List.ofFn (g i)).flatten ++ T)
       (H.length + (i.val*q+j.val)) = f i j := by
  simp only [List.append_assoc, get_append_r]
  rw [get_append_l, flat_get]
  rw [flat_ofFn, List.length_ofFn]
  exact lt_of_eq_of_lt (by simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]) (finProdFinEquiv (i,j)).isLt
theorem rd_mul {q : ℕ} (f g : Fin q → Fin q → ℕ) (H T : List ℕ) (i j : Fin q) :
    rd (H ++ (List.ofFn fun i => List.ofFn (f i)).flatten ++ (List.ofFn fun i => List.ofFn (g i)).flatten ++ T)
       (H.length + q*q + (i.val*q+j.val)) = g i j := by
  have h : (H ++ (List.ofFn fun i => List.ofFn (f i)).flatten).length = H.length + q*q := by
    rw [List.length_append, flat_ofFn, List.length_ofFn]
  rw [← h, List.append_assoc (H ++ _), get_append_r, get_append_l, flat_get]
  rw [flat_ofFn, List.length_ofFn]
  exact lt_of_eq_of_lt (by simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]) (finProdFinEquiv (i,j)).isLt
theorem rd_constants {n : ℕ} (f : Fin n → Fin n → Fin n → ℕ) (H : List ℕ) (i j k : Fin n) :
    rd (H ++ (List.ofFn fun i => (List.ofFn fun j => List.ofFn (f i j)).flatten).flatten)
       (H.length + ((i.val*n+j.val)*n+k.val)) = f i j k := by
  rw [get_append_r]
  simp_rw [flat_ofFn (fun j k => f _ j k)]
  let p := finProdFinEquiv (j,k)
  convert flat_get (fun i (x : Fin (n*n)) => f i (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2) i p using 1
  · congr 1
    simp only [p, finProdFinEquiv_apply_val]
    ring
  · simp [p]

section Data
variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {q n : ℕ}
variable (e : K ≃ Fin q) (b : Module.Basis (Fin n) K A)
theorem table_sz : sz (tableInput e b) = q := rfl
theorem table_dim : dim (tableInput e b) = n := rfl
theorem table_az : az (tableInput e b) = (e 0).val := rfl
theorem table_ao : ao (tableInput e b) = (e 1).val := rfl
theorem fa_ok (x y : K) : fa (tableInput e b) (e x).val (e y).val = (e (x+y)).val := by
  simp only [fa, table_sz]
  simpa only [tableInput, List.append_assoc, List.length_cons, List.length_nil, Equiv.symm_apply_apply] using
    rd_add (fun i j => (e (e.symm i + e.symm j)).val) (fun i j => (e (e.symm i * e.symm j)).val)
      [q,n,(e 0).val,(e 1).val] _ (e x) (e y)
theorem fm_ok (x y : K) : fm (tableInput e b) (e x).val (e y).val = (e (x*y)).val := by
  simp only [fm, table_sz]
  simpa only [tableInput, List.append_assoc, List.length_cons, List.length_nil, Equiv.symm_apply_apply] using
    rd_mul (fun i j => (e (e.symm i + e.symm j)).val) (fun i j => (e (e.symm i * e.symm j)).val)
      [q,n,(e 0).val,(e 1).val] _ (e x) (e y)
theorem mc_ok (i j k : Fin n) : mc (tableInput e b) i.val j.val k.val = (e (b.repr (b i * b j) k)).val := by
  let H := ([q,n,(e 0).val,(e 1).val] ++ (List.ofFn fun i : Fin q => List.ofFn fun j : Fin q =>
    (e (e.symm i + e.symm j)).val).flatten) ++ (List.ofFn fun i : Fin q => List.ofFn fun j : Fin q =>
    (e (e.symm i * e.symm j)).val).flatten
  have h : H.length = 4+q*q+q*q := by simp only [H, List.length_append, flat_ofFn, List.length_ofFn]; rfl
  have hr := rd_constants (fun i j k => (e (b.repr (b i*b j) k)).val) H i j k
  rw [h] at hr
  simp only [mc, table_sz, table_dim]
  simpa only [tableInput, H, List.append_assoc] using hr

noncomputable def enc : A ≃ Fin (q^n) := b.equivFun.toEquiv.trans ((Equiv.arrowCongr (Equiv.refl (Fin n)) e).trans finFunctionFinEquiv)
theorem coord_ok (a : A) (k : Fin n) :
    coord (tableInput e b) (enc e b a).val k.val = (e (b.repr a k)).val := by
  change digit q _ _ = _
  change (finFunctionFinEquiv.symm (enc e b a) k).val = _
  simp [enc]
theorem fold_ok (m : ℕ) (f : ℕ → ℕ) (g : Fin m → K)
    (h : ∀ i : Fin m, f i.val = (e (g i)).val) : fold (tableInput e b) f m = (e (∑ i, g i)).val := by
  induction m with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty]; exact table_az e b
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    change fa (tableInput e b) (fold (tableInput e b) f m) (f m) = _
    rw [ih (fun i => g i.castSucc) (fun i => h i.castSucc)]
    have he : f m = (e (g (Fin.last m))).val := h (Fin.last m)
    rw [he, fa_ok]
theorem va_ok (x y z : A) : va (tableInput e b) (enc e b x).val (enc e b y).val (enc e b z).val ↔ z = x+y := by
  simp only [va, table_dim, allF, coord_ok, fa_ok, Fin.val_eq_val, Equiv.apply_eq_iff_eq]
  constructor
  · intro h
    exact b.repr.injective (Finsupp.ext fun k => by simpa only [map_add, Finsupp.add_apply] using h k)
  · intro h k
    simpa only [map_add, Finsupp.add_apply] using congrArg (fun a => b.repr a k) h
theorem vs_ok (r : K) (x z : A) : vs (tableInput e b) (e r).val (enc e b x).val (enc e b z).val ↔ z = r • x := by
  simp only [vs, table_dim, allF, coord_ok, fm_ok, Fin.val_eq_val, Equiv.apply_eq_iff_eq]
  constructor
  · intro h
    exact b.repr.injective (Finsupp.ext fun k => by simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using h k)
  · intro h k
    simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using congrArg (fun a => b.repr a k) h
theorem vm_ok (x y z : A) : vm (tableInput e b) (enc e b x).val (enc e b y).val (enc e b z).val ↔ z = x*y := by
  have h (k : Fin n) : fold (tableInput e b) (fun i =>
      fold (tableInput e b) (fun j => fm (tableInput e b)
      (fm (tableInput e b) (coord (tableInput e b) (enc e b x).val i)
        (coord (tableInput e b) (enc e b y).val j)) (mc (tableInput e b) i j k.val)) n) n =
        (e (b.repr (x*y) k)).val := by
    rw [fold_ok e b _ _ (fun i => ∑ j : Fin n, (b.repr x i * b.repr y j) * b.repr (b i * b j) k)]
    · congr 2
      conv_rhs => rw [← b.sum_equivFun x, ← b.sum_equivFun y]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
        Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    · intro i
      apply fold_ok
      intro j
      rw [coord_ok, coord_ok, mc_ok, fm_ok, fm_ok]
  simp only [vm, table_dim, allF, h, coord_ok, Fin.val_eq_val, Equiv.apply_eq_iff_eq]
  exact ⟨fun h => b.repr.injective (Finsupp.ext h), fun h k => congrArg (fun a => b.repr a k) h⟩
theorem vu_ok (p : Fin n) (x : A) : vu (tableInput e b) p.val (enc e b x).val ↔ x = b p := by
  classical
  rw [vu, table_dim, allF]
  have aux (k : Fin n) : (if k.val = p.val then ao (tableInput e b) else az (tableInput e b)) = (e (b.repr (b p) k)).val := by
    rw [table_az, table_ao]
    by_cases h : k = p
    · subst k; simp
    · simp [Fin.val_eq_val, h, Module.Basis.repr_self]
  simp only [coord_ok, aux]
  simp only [Fin.val_eq_val, Equiv.apply_eq_iff_eq]
  exact ⟨fun h => b.repr.injective (Finsupp.ext h), fun h k => congrArg (fun a => b.repr a k) h⟩

variable {F G : ℕ → ℕ} {T S : A → A}
theorem lin_iff (hF : ∀ a, F (enc e b a).val = (enc e b (T a)).val) :
    goodLin (tableInput e b) F ↔
    (∀ x y, T (x+y) = T x + T y) ∧ (∀ (r : K) x, T (r • x) = r • T x) := by
  simp only [goodLin, cardV, table_sz, table_dim]
  simp only [allC (enc e b), allC e, hF, va_ok, vs_ok]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨fun x y => h x y (x+y) rfl, fun r x => h' r x (r • x) rfl⟩
  · rintro ⟨h,h'⟩
    exact ⟨fun x y z hz => hz.symm ▸ h x y, fun r x z hz => hz.symm ▸ h' r x⟩
theorem eq_code (x y : A) : (enc e b x).val = (enc e b y).val ↔ x = y := by
  rw [Fin.val_eq_val, Equiv.apply_eq_iff_eq]
theorem basis_iff (hF : ∀ a, F (enc e b a).val = (enc e b (T a)).val) :
    goodBasis (tableInput e b) F ↔
    ((∀ x y, T (x+y) = T x + T y) ∧ (∀ (r : K) x, T (r • x) = r • T x)) ∧ Function.Injective T := by
  simp only [goodBasis, lin_iff e b hF, cardV, table_sz, table_dim]
  simp only [allC (enc e b), hF, eq_code]
  rfl
theorem star_iff (hG : ∀ a, G (enc e b a).val = (enc e b (S a)).val) :
    goodStar (tableInput e b) G ↔
    ((∀ x y, S (x+y) = S x + S y) ∧ (∀ (r : K) x, S (r • x) = r • S x)) ∧
    Function.Involutive S ∧ (∀ x y, S (x*y) = S y * S x) := by
  simp only [goodStar, lin_iff e b hG, cardV, table_sz, table_dim]
  simp only [allC (enc e b), hG, eq_code, vm_ok]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h x y => h x y (x*y) rfl, fun h x y z hz => hz.symm ▸ h x y⟩

variable {l : ℕ} {m : ℕ → ℕ} {I : ℕ → ℕ → ℕ → ℕ} {o : ℕ → ℕ → Prop}
variable (C : Module.Basis (J (fun i : Fin l => m i)) K A) (E : J (fun i : Fin l => m i) ≃ Fin n)
theorem swap_iff (hI : ∀ p, (E p).val = I p.1 p.2.1 p.2.2)
    (hF : ∀ a, F (enc e b a).val = (enc e b (T a)).val)
    (hG : ∀ a, G (enc e b a).val = (enc e b (S a)).val) (hinj : Function.Injective T)
    (hCa : ∀ p, T (C p) = b (E p)) :
    goodSwap (tableInput e b) l m I F G ↔
    ∀ (i : Fin l) (s t : Fin (m i)), S (C ⟨i,s,t⟩) = C ⟨i,t,s⟩ := by
  have aux (p : J (fun i : Fin l => m i)) (x : A) :
      vu (tableInput e b) (I p.1 p.2.1 p.2.2) (enc e b (T x)).val ↔ x = C p := by
    rw [← hI p, vu_ok, ← hCa p, hinj.eq_iff]
  simp only [goodSwap, cardV, table_sz, table_dim]
  simp only [allC (enc e b), hG, hF]
  simp only [allF]
  constructor
  · intro h i s t
    exact (aux ⟨i,t,s⟩ _).mp (h i s t _ ((aux ⟨i,s,t⟩ _).mpr rfl))
  · intro h i s t x hx
    have he := (aux ⟨i,s,t⟩ x).mp hx
    exact (aux ⟨i,t,s⟩ _).mpr (he.symm ▸ h i s t)
theorem cell_iff (hI : ∀ p, (E p).val = I p.1 p.2.1 p.2.2)
    (ord : PartialOrder (Fin l)) (ho : ∀ i j : Fin l, @LE.le _ ord.toLE i j ↔ o i j)
    (hm : ∀ i : Fin l, m i ≤ n) (hF : ∀ a, F (enc e b a).val = (enc e b (T a)).val)
    (hinj : Function.Injective T) (hCa : ∀ p, T (C p) = b (E p))
    (hCr : ∀ a p, C.equivFun a p = b.repr (T a) (E p)) :
    goodCell (tableInput e b) l m o I F ↔
    ∀ (a : A) (i : Fin l) (s : Fin (m i)), ∃ r : Fin (m i) → K, ∀ t : Fin (m i), ∀ p : J (fun i : Fin l => m i),
      ¬ @LT.lt (Fin l) ord.toPreorder.toLT p.1 i →
      C.equivFun (a * C ⟨i,s,t⟩) p = ∑ u, if (⟨i,u,t⟩ : J (fun i : Fin l => m i)) = p then r u else 0 := by
  classical
  have aux (p : J (fun i : Fin l => m i)) (x : A) :
      vu (tableInput e b) (I p.1 p.2.1 p.2.2) (enc e b (T x)).val ↔ x = C p := by
    rw [← hI p, vu_ok, ← hCa p, hinj.eq_iff]
  have lower (i : Fin l) (p : J (fun i : Fin l => m i)) :
      (∃ (j : Fin l) (u v : Fin (m j)), (o j i ∧ j.val ≠ i.val) ∧ I j u v = (E p).val) ↔
      @LT.lt (Fin l) ord.toLT p.1 i := by
    constructor
    · rintro ⟨j,u,v,⟨hji,hne⟩,hk⟩
      have he : (⟨j,u,v⟩ : J (fun i : Fin l => m i)) = p := E.injective (Fin.ext ((hI ⟨j,u,v⟩).trans hk))
      subst p
      exact @lt_of_le_of_ne _ ord _ _ ((ho _ _).mpr hji) (fun h => hne (congrArg Fin.val h))
    · intro h
      exact ⟨p.1,p.2.1,p.2.2,⟨(ho _ _).mp (@le_of_lt _ ord.toPreorder _ _ h),
        fun h' => (@ne_of_lt _ ord.toPreorder _ _ h) (Fin.ext h')⟩,(hI p).symm⟩
  let coeff (i : Fin l) (r : A) (u : Fin (m i)) := b.repr r (Fin.castLE (hm i) u)
  have dc (i : Fin l) (u : Fin (m i)) (r : A) :
      coord (tableInput e b) (enc e b r).val u.val = (e (coeff i r u)).val := coord_ok e b r (Fin.castLE (hm i) u)
  have calc_rhs (i : Fin l) (t : Fin (m i)) (p : J (fun i : Fin l => m i)) (r : A) :
      fold (tableInput e b) (fun u => if I i u t = (E p).val then coord (tableInput e b) (enc e b r).val u else az (tableInput e b)) (m i) =
        (e (∑ u, if (⟨i,u,t⟩ : J (fun i : Fin l => m i)) = p then coeff i r u else 0)).val := by
    apply fold_ok
    intro u
    have ha : I i u t = (E p).val ↔ (⟨i,u,t⟩ : J (fun i : Fin l => m i)) = p := by
      rw [← hI ⟨i,u,t⟩, Fin.val_eq_val, Equiv.apply_eq_iff_eq]
    by_cases hu : (⟨i,u,t⟩ : J (fun i : Fin l => m i)) = p
    · simp only [if_pos hu, if_pos (ha.mpr hu), dc]
    · simp only [if_neg hu, if_neg (fun h => hu (ha.mp h)), table_az]
  have cs (i : Fin l) (r : Fin (m i) → K) : ∃ z : A, coeff i z = r := by
    let f : Fin n → K := fun k => if hk : k.val < m i then r ⟨k.val,hk⟩ else 0
    refine ⟨b.equivFun.symm f, ?_⟩
    funext u
    change b.equivFun (b.equivFun.symm f) (Fin.castLE (hm i) u) = r u
    simp only [LinearEquiv.apply_symm_apply, f, Fin.val_castLE, u.isLt, dite_true, Fin.eta]
  simp only [goodCell, cardV, table_sz, table_dim]
  simp only [allC (enc e b), exC (enc e b), hF, vm_ok]
  simp only [allF, exF]
  constructor
  · intro h a i s
    obtain ⟨r,hr⟩ := h a i s
    refine ⟨coeff i r, ?_⟩
    intro t p hp
    have hh := hr t _ ((aux ⟨i,s,t⟩ _).mpr rfl) _ rfl (E p) (fun h' => hp ((lower i p).mp h'))
    rw [coord_ok, calc_rhs, Fin.val_eq_val, Equiv.apply_eq_iff_eq] at hh
    exact (hCr _ _).trans hh
  · intro h a i s
    obtain ⟨r,hr⟩ := h a i s
    obtain ⟨z,hz⟩ := cs i r
    refine ⟨z, ?_⟩
    intro t x hx y hy k hk
    have hx' := (aux ⟨i,s,t⟩ x).mp hx
    subst x
    subst y
    obtain ⟨p,rfl⟩ := E.surjective k
    rw [coord_ok, calc_rhs, hz, Fin.val_eq_val, Equiv.apply_eq_iff_eq, ← hCr]
    exact hr t p (fun h' => hk ((lower i p).mpr h'))
end Data

section Algebra
variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {l n : ℕ} {m : Fin l → ℕ}
variable (C : Module.Basis (J m) K A) (b : Module.Basis (Fin n) K A) (E : J m ≃ Fin n)
noncomputable def Tof := (C.reindex E).equivFun.trans b.equivFun.symm
noncomputable def Cof (T : A ≃ₗ[K] A) := (b.map T.symm).reindex E.symm
theorem Tof_repr (a : A) (p : J m) : b.repr (Tof C b E a) (E p) = C.equivFun a p := by
  change b.equivFun (b.equivFun.symm ((C.reindex E).equivFun a)) (E p) = _
  rw [LinearEquiv.apply_symm_apply]
  simp [Module.Basis.equivFun_apply]
theorem Tof_on (p : J m) : Tof C b E (C p) = b (E p) := by
  have he : (C.reindex E) (E p) = C p := by simp
  change b.equivFun.symm ((C.reindex E).equivFun (C p)) = _
  rw [← he]
  apply b.equivFun.injective
  classical
  funext k
  simp only [LinearEquiv.apply_symm_apply, Module.Basis.equivFun_self]
theorem Cof_repr (T : A ≃ₗ[K] A) (a : A) (p : J m) :
    (Cof b E T).equivFun a p = b.repr (T a) (E p) := by simp [Cof, Module.Basis.equivFun_apply]
theorem Cof_on (T : A ≃ₗ[K] A) (p : J m) : T (Cof b E T p) = b (E p) := by simp [Cof]
theorem basis_bound (Cb : Module.Basis (J m) K A) (bb : Module.Basis (Fin n) K A)
    (hm : ∀ i, 0 < m i) : l ≤ n ∧ (∀ i, m i ≤ n) ∧ Nonempty (J m ≃ Fin n) := by
  classical
  have hn : Fintype.card (J m) = n := by
    rw [← Module.finrank_eq_card_basis Cb, Module.finrank_eq_card_basis bb, Fintype.card_fin]
  let E := Fintype.equivOfCardEq (hn.trans (Fintype.card_fin n).symm)
  refine ⟨?_, ?_, ⟨E⟩⟩
  · rw [← Fintype.card_fin l, ← hn]
    let f (i : Fin l) : J m := ⟨i, ⟨0,hm i⟩, ⟨0,hm i⟩⟩
    exact Fintype.card_le_of_injective f (fun i j h => congrArg Sigma.fst h)
  · intro i
    rw [← Fintype.card_fin (m i), ← hn]
    let f (s : Fin (m i)) : J m := ⟨i,s,⟨0,hm i⟩⟩
    apply Fintype.card_le_of_injective f
    intro s t he
    have hp : (s, (⟨0,hm i⟩ : Fin (m i))) = (t, ⟨0,hm i⟩) := by simpa [f] using he
    exact congrArg Prod.fst hp
lemma support_coord (U : Set (J m)) (a : A) :
    a ∈ Submodule.span K (C '' U) ↔ ∀ p ∉ U, C.equivFun a p = 0 := by
  classical
  constructor
  · intro h p hp
    let f : A →ₗ[K] K := (LinearMap.proj p).comp C.equivFun.toLinearMap
    have hker : Submodule.span K (C '' U) ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      have hne : j ≠ p := by aesop
      simp [f, Module.Basis.equivFun_self, hne]
    exact hker h
  · intro h
    rw [← C.sum_equivFun a]
    apply Submodule.sum_mem
    intro p _
    by_cases hp : p ∈ U
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)
    · simp [h p hp]
lemma cell_coord (ord : PartialOrder (Fin l)) (a : A) (i : Fin l) (s t : Fin (m i)) (r : Fin (m i) → K) :
    a * C ⟨i,s,t⟩ - (∑ u, r u • C ⟨i,u,t⟩) ∈
      Submodule.span K (C '' {p | @LT.lt (Fin l) ord.toPreorder.toLT p.1 i}) ↔
    ∀ p : J m, ¬ @LT.lt (Fin l) ord.toPreorder.toLT p.1 i →
      C.equivFun (a * C ⟨i,s,t⟩) p = ∑ u, if (⟨i,u,t⟩ : J m) = p then r u else 0 := by
  classical
  rw [support_coord]
  simp only [Set.mem_ofPred_eq, map_sub, map_sum, map_smul, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply,
    Module.Basis.equivFun_self, smul_eq_mul, mul_ite, mul_one, mul_zero, sub_eq_zero]
lemma algEquiv_of_invol (g : A →ₗ[K] A) (h2 : Function.Involutive g)
    (h : ∀ a b, g (a*b) = g b * g a) : ∃ σ : A ≃ₐ[K] Aᵐᵒᵖ, (∀ a, MulOpposite.unop (σ a) = g a) := by
  let T : A ≃ₗ[K] Aᵐᵒᵖ := (LinearEquiv.ofBijective g ⟨h2.injective,h2.surjective⟩).trans (MulOpposite.opLinearEquiv K)
  have h1 : g 1 = 1 := by
    obtain ⟨a, ha⟩ := h2.surjective 1
    have hh := h a 1
    simpa [ha] using hh.symm
  refine ⟨AlgEquiv.ofLinearEquiv T ?_ ?_, fun _ => rfl⟩
  · exact congrArg MulOpposite.op h1
  · intro a b
    exact congrArg MulOpposite.op (h a b)
end Algebra

section Correct
variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {q n : ℕ}
variable (e : K ≃ Fin q) (b : Module.Basis (Fin n) K A)
set_option maxHeartbeats 1000000 in
theorem scan_iff : scan (tableInput e b) ↔ Cellular K A := by
  classical
  simp only [scan, cardV, table_sz, table_dim]
  constructor
  · rintro ⟨l,hl,c,hc,d,hd,v,hv,f,hf,g,hg,hShape,hBasis,hStar,hSwap,hCell⟩
    let m := digit (n+1) c
    let F := digit (q^n) f
    let G := digit (q^n) g
    obtain ⟨hm,ord,E,ho,hI⟩ := (shape_iff _ _ _ _ _).mp hShape
    have hN : 0 < q^n := pow_pos (Nat.zero_lt_of_lt (e 0).isLt) _
    let T₀ (a : A) : A := (enc e b).symm ⟨F (enc e b a).val, Nat.mod_lt _ hN⟩
    let S₀ (a : A) : A := (enc e b).symm ⟨G (enc e b a).val, Nat.mod_lt _ hN⟩
    have hF (a : A) : F (enc e b a).val = (enc e b (T₀ a)).val := by simp [T₀]
    have hG (a : A) : G (enc e b a).val = (enc e b (S₀ a)).val := by simp [S₀]
    obtain ⟨⟨hadd,hsmul⟩,hinj⟩ := (basis_iff e b hF).mp hBasis
    obtain ⟨⟨gsum,gsmul⟩,ginv,gmul⟩ := (star_iff e b hG).mp hStar
    let Fm : A →ₗ[K] A := { toFun := T₀, map_add' := hadd, map_smul' := hsmul }
    let Gm : A →ₗ[K] A := { toFun := S₀, map_add' := gsum, map_smul' := gsmul }
    have : Finite A := Finite.of_equiv _ (enc e b).symm
    let T : A ≃ₗ[K] A := LinearEquiv.ofBijective Fm (Finite.injective_iff_bijective.mp hinj)
    obtain ⟨σ,hσ⟩ := algEquiv_of_invol Gm ginv gmul
    let C := Cof b E T
    have hs := (swap_iff e b C E hI hF hG hinj (Cof_on b E T)).mp hSwap
    have hcell := (cell_iff e b C E hI ord ho (fun i => (hm i).2) hF hinj (Cof_on b E T) (Cof_repr b E T)).mp hCell
    refine ⟨l,ord,(fun i => m i),fun i => (hm i).1,C,σ,?_,?_,?_⟩
    · intro a
      change MulOpposite.unop (σ (MulOpposite.unop (σ a))) = a
      rw [hσ, hσ]
      exact ginv a
    · intro i s t
      rw [hσ]
      exact hs i s t
    · intro a i s
      obtain ⟨r,hr⟩ := hcell a i s
      exact ⟨r, fun t => (cell_coord C ord a i s t r).mpr (hr t)⟩
  · rintro ⟨l,ord,m,hm,C,σ,hinv,hs,hcell⟩
    obtain ⟨hl,hmn,⟨E⟩⟩ := basis_bound C b hm
    let mm (i : Fin n) : Fin (n+1) := if hi : i.val < l then ⟨m ⟨i.val,hi⟩, Nat.lt_succ_of_le (hmn ⟨i.val,hi⟩)⟩ else 0
    obtain ⟨c,hc,dc⟩ := tab1 mm
    have he : m = fun i : Fin l => digit (n+1) c i.val := by
      funext i
      have hh := dc (i.castLE hl)
      simpa [mm, i.isLt] using hh.symm
    clear dc mm
    subst m
    obtain ⟨⟨d,hd,ho⟩,⟨v,hv,hI⟩⟩ := shape_tab hl hmn ord E
    let T := Tof C b E
    let S := σ.toLinearEquiv.trans (MulOpposite.opLinearEquiv K).symm
    obtain ⟨f,hf,df⟩ := tab1 (fun i => enc e b (T ((enc e b).symm i)))
    obtain ⟨g,hg,dg⟩ := tab1 (fun i => enc e b (S ((enc e b).symm i)))
    have hF (a : A) : digit (q^n) f (enc e b a).val = (enc e b (T a)).val := by simpa using df (enc e b a)
    have hG (a : A) : digit (q^n) g (enc e b a).val = (enc e b (S a)).val := by simpa using dg (enc e b a)
    have hS (a : A) : S a = MulOpposite.unop (σ a) := rfl
    refine ⟨l,Nat.lt_succ_of_le hl,c,hc,d,hd,v,hv,f,hf,g,hg,?_,?_,?_,?_,?_⟩
    · exact (shape_iff _ _ _ _ _).mpr ⟨fun i => ⟨hm i,hmn i⟩,ord,E,ho,hI⟩
    · exact (basis_iff e b hF).mpr ⟨⟨T.map_add, T.map_smul⟩,T.injective⟩
    · refine (star_iff e b hG).mpr ⟨⟨S.map_add, S.map_smul⟩,hinv,?_⟩
      intro x y
      change MulOpposite.unop (σ (x*y)) = _
      rw [map_mul, MulOpposite.unop_mul, hS, hS]
    · exact (swap_iff e b C E hI hF hG T.injective (Tof_on C b E)).mpr hs
    · apply (cell_iff e b C E hI ord ho hmn hF T.injective (Tof_on C b E) (fun a p => (Tof_repr C b E a p).symm)).mpr
      intro a i s
      obtain ⟨r,hr⟩ := hcell a i s
      exact ⟨r,fun t => (cell_coord C ord a i s t r).mp (hr t)⟩
end Correct
end OMA.CellTest

open OMA.CellTest in
theorem OMA.solution : type_of% @OMA.S_mo_306061.main := by
  classical
  refine ⟨fun L => Part.some (decide (scan L)), pscan.decide.to_comp.partrec, ?_⟩
  intro K A _ _ _ q n e b
  refine ⟨decide (scan (S_mo_306061.tableInput e b)), by simp, ?_⟩
  rw [decide_eq_true_eq, scan_iff]
