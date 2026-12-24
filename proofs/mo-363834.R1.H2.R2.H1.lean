import OMAReductions.R_mo_363834_R1_H2_R2

/-! The two parity chains in the sorted order form one undirected cycle. -/
namespace SortedCircle
variable {V : Type} {n : ℕ}

def L (i : Fin n) : Fin n := ⟨i.val - 1, by omega⟩
def U (i : Fin n) : Fin n := ⟨min (i.val + 1) (n - 1), by omega⟩
def z (i : Fin n) : Fin n :=
  ⟨if i.val % 2 = 0 then i.val / 2 else n - 1 - i.val / 2, by split <;> omega⟩
def d (i : Fin n) : Fin n :=
  ⟨if i.val % 2 = 0 then n - 1 - i.val / 2 else i.val / 2, by split <;> omega⟩

lemma zinj : Function.Injective (@z n) := by
  intro i j he
  have e := congrArg Fin.val he
  simp only [z] at e
  split_ifs at e <;> omega

lemma dinj : Function.Injective (@d n) := by
  intro i j he
  have e := congrArg Fin.val he
  simp only [d] at e
  split_ifs at e <;> omega

lemma step (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [coe_finRotate]
    split_ifs <;> simp_all only [Fin.last, Fin.ext_iff] <;> omega

lemma trace (i : Fin n) :
    (z (L i) = d i ∧ z (U i) = finRotate n (d i)) ∨
    (z (U i) = d i ∧ z (L i) = finRotate n (d i)) := by
  have pos (t : Fin n) : t.val = 2 * (z t).val ∨ t.val + 2 * (z t).val + 1 = 2 * n := by
    unfold z
    dsimp only
    split <;> omega
  have mark : (d i).val + (z i).val + 1 = n := by
    simp only [z, d]
    split <;> omega
  have hl : (L i).val = i.val - 1 := rfl
  have hu : (U i).val = min (i.val + 1) (n-1) := rfl
  have sr : (finRotate n (d i)).val = (d i).val + 1 ∨
      ((d i).val + 1 = n ∧ (finRotate n (d i)).val = 0) := by
    rw [step]
    split <;> omega
  have a := pos (L i)
  have b := pos (U i)
  have c := pos i
  simp only [Fin.ext_iff]
  omega

lemma rev_step (i : Fin n) :
    finRotate n (finRotate n i).rev = i.rev := by
  simp only [Fin.ext_iff, step, Fin.val_rev]
  split_ifs <;> omega

abbrev Rel (V : Type) := V → V → V → V → Prop

def Sym (R : Rel V) : Prop :=
  (∀ a b c e, R a b c e ↔ R b a c e) ∧
  (∀ a b c e, R a b c e ↔ R c e a b) ∧
  (∀ a b c e, R a b c e → R a e c b → a = c)

def Cyc (R : Rel V) (f : Fin n → V) : Prop :=
  ∀ i j : Fin n, R (f i) (f (finRotate n i)) (f j) (f (finRotate n j)) → i = j

def Zig (R : Rel V) (f : Fin n → V) : Prop :=
  ∀ i j, R (f (L i)) (f (U i)) (f (L j)) (f (U j)) → i = j

variable {R : Rel V}

lemma Sym.right (s : Sym R) (a b c e : V) : R a b c e ↔ R a b e c := by
  rw [s.2.1 a b, s.1, s.2.1 e c]

lemma Sym.cancel (s : Sym R) {a b c : V} (h : R a b c b) : a = c :=
  s.2.2 a b c b h h

lemma Sym.compat (s : Sym R) (f : Fin n → V) (i j : Fin n) :
    R (f (z (L i))) (f (z (U i))) (f (z (L j))) (f (z (U j))) ↔
      R (f (d i)) (f (finRotate n (d i))) (f (d j)) (f (finRotate n (d j))) := by
  rcases trace i with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases trace j with ⟨c,e⟩ | ⟨c,e⟩
  · rw [a,b,c,e]
  · rw [a,b,c,e,s.right]
  · rw [a,b,c,e,s.1]
  · rw [a,b,c,e,s.1,s.right]

theorem via_z (s : Sym R) (f : Fin n → V) : Zig R (f ∘ z) ↔ Cyc R f := by
  constructor
  · intro good i j
    obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.mp dinj) i
    obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.mp dinj) j
    intro h
    exact congrArg d (good _ _ ((s.compat _ _ _).mpr h))
  · intro good i j h
    exact dinj (good _ _ ((s.compat _ _ _).mp h))

theorem reversed (s : Sym R) {f : Fin n → V} (hf : Cyc R f) :
    Cyc R (fun i => f i.rev) := by
  intro i j h
  have e : (finRotate n i).rev = (finRotate n j).rev := by
    apply hf
    rw [rev_step, rev_step, s.1, s.right]
    exact h
  exact (finRotate n).injective (Fin.rev_injective e)

lemma cyclic_of_zig {R : Rel (Fin n)} {f : Fin n → Fin n} (s : Sym R)
    (hf : Function.Injective f) (good : Zig R f) :
    ∃ π : Equiv.Perm (Fin n), Cyc R π := by
  let Z := Equiv.ofBijective (@z n) (Finite.injective_iff_bijective.mp zinj)
  let F := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  refine ⟨Z.symm.trans F, (via_z s _).mp ?_⟩
  have e : ((Z.symm.trans F : Equiv.Perm (Fin n)) ∘ z) = f := by
    funext i
    change F (Z.symm (Z i)) = F i
    rw [Z.symm_apply_apply]
  rw [e]
  exact good

end SortedCircle



/-! Compatible orderings inside one level set. -/
namespace SortedCircle
variable {V : Type} {R : Rel V} {n : ℕ}

lemma Sym.sep (s : Sym R) {f : Fin n → V} (hf : Function.Injective f)
    {a b c e : Fin n} (h : R (f a) (f b) (f c) (f e)) :
    (a = c ↔ b = e) ∧ (a = e ↔ b = c) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro rfl
    exact hf (s.cancel ((s.right _ _ _ _).mp ((s.1 _ _ _ _).mp h)))
  · rintro rfl
    exact hf (s.cancel h)
  · rintro rfl
    exact hf (s.cancel ((s.1 _ _ _ _).mp h))
  · rintro rfl
    exact hf (s.cancel ((s.right _ _ _ _).mp h))

lemma four_ok (s : Sym R) (f : Fin 4 → V) (hf : Function.Injective f)
    (h1 : ¬ R (f 0) (f 1) (f 2) (f 3)) (h2 : ¬ R (f 1) (f 2) (f 3) (f 0)) :
    Cyc R f := by
  intro i j h
  have sep := s.sep hf h
  have rot (i : Fin 4) : finRotate 4 i =
      match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 := by fin_cases i <;> decide
  rw [rot,rot] at h sep
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rfl
    | exact False.elim (h1 h)
    | exact False.elim (h2 h)
    | exact False.elim (h1 ((s.2.1 _ _ _ _).mp h))
    | exact False.elim (h2 ((s.2.1 _ _ _ _).mp h))
    | exfalso; revert sep; decide

lemma four_perm (s : Sym R) (f : Fin 4 → V) (hf : Function.Injective f) :
    ∃ g : Fin 4 → V, Function.Injective g ∧ (∀ i, ∃ j, g i = f j) ∧ Cyc R g := by
  have aux (a b c e : Fin 4) (ne : a ≠ c) (h : R (f a) (f b) (f c) (f e)) :
      ¬ R (f a) (f e) (f c) (f b) := fun h' => ne (hf (s.2.2 _ _ _ _ h h'))
  by_cases h1 : R (f 0) (f 1) (f 2) (f 3)
  · let σ := Equiv.swap (1 : Fin 4) 2
    refine ⟨f ∘ σ, hf.comp σ.injective, fun i => ⟨σ i,rfl⟩, four_ok s _ (hf.comp σ.injective) ?_ ?_⟩
    · change ¬ R (f 0) (f 2) (f 1) (f 3)
      rw [s.right]
      exact aux 0 1 3 2 (by decide) ((s.right _ _ _ _).mp h1)
    · change ¬ R (f 2) (f 1) (f 3) (f 0)
      rw [s.2.1,s.1]
      exact aux 0 1 2 3 (by decide) h1
  by_cases h2 : R (f 1) (f 2) (f 3) (f 0)
  · let σ := Equiv.swap (2 : Fin 4) 3
    refine ⟨f ∘ σ, hf.comp σ.injective, fun i => ⟨σ i,rfl⟩, four_ok s _ (hf.comp σ.injective) ?_ ?_⟩
    · change ¬ R (f 0) (f 1) (f 3) (f 2)
      exact fun h => h1 ((s.right _ _ _ _).mp h)
    · change ¬ R (f 1) (f 3) (f 2) (f 0)
      rw [s.right]
      exact aux 1 2 0 3 (by decide) ((s.right _ _ _ _).mp h2)
  exact ⟨f,hf,fun i => ⟨i,rfl⟩,four_ok s f hf h1 h2⟩

def Smaller (R : Rel V) (n : ℕ) :=
  ∀ m : ℕ, 5 ≤ m → m < n → ∀ f : Fin m → V, Function.Injective f →
  ∃ π : Equiv.Perm (Fin m), Cyc R (f ∘ π)

def Entry {m : ℕ} (R : Rel V) (f : Fin n → V) (a : ℕ) (w : Fin m → V) :=
  ∀ (p q : Fin n) (j k : Fin m), p.val + 2 = a → q.val + 1 = a →
    j.val = 0 → k.val = 1 → ¬ R (f p) (w j) (f q) (w k)

lemma entry_choices {a m : ℕ} (s : Sym R) {f : Fin n → V} (hf : Function.Injective f)
    {w v : Fin m → V}
    (swap : ∀ j k : Fin m, j.val = 0 → k.val = 1 → w j = v k ∧ w k = v j) :
    Entry R f a w ∨ Entry R f a v := by
  by_contra bad
  unfold Entry at bad
  push Not at bad
  obtain ⟨⟨p,q,j,k,hp,hq,hj,hk,h⟩,⟨p',q',j',k',hp',hq',hj',hk',h'⟩⟩ := bad
  obtain ⟨e,g⟩ := swap j k hj hk
  rw [show p' = p by omega, show q' = q by omega, show j' = j by omega,
      show k' = k by omega, ← e, ← g] at h'
  have := hf (s.2.2 _ _ _ _ h h')
  omega

lemma level {a m : ℕ} (s : Sym R) {f : Fin n → V} (hf : Function.Injective f)
    (sm : Smaller R n) (hm : m < n) (g : Fin m → V) (hg : Function.Injective g) :
    ∃ w : Fin m → V, Function.Injective w ∧ (∀ i, ∃ j, w i = g j) ∧
    (4 ≤ m → Zig R w) ∧ Entry R f a w := by
  have rotate : ∃ w : Fin m → V, Function.Injective w ∧ (∀ i, ∃ j, w i = g j) ∧
      (4 ≤ m → Cyc R w) := by
    by_cases small : m < 4
    · exact ⟨g,hg,fun i => ⟨i,rfl⟩,fun ht => by omega⟩
    by_cases four : m = 4
    · subst m
      obtain ⟨w,hw,r,c⟩ := four_perm s g hg
      exact ⟨w,hw,r,fun _ => c⟩
    obtain ⟨π,hπ⟩ := sm m (by omega) hm g hg
    exact ⟨g ∘ π, hg.comp π.injective,fun i => ⟨π i,rfl⟩,fun _ => hπ⟩
  obtain ⟨w,hw,wr,wc⟩ := rotate
  let v : Fin m → V := fun i => w i.rev
  have sw (j k : Fin m) (hj : j.val = 0) (hk : k.val = 1) :
      (w ∘ z) j = (v ∘ z) k ∧ (w ∘ z) k = (v ∘ z) j := by
    dsimp only [v, Function.comp_apply]
    constructor <;> apply congrArg w <;> simp only [Fin.ext_iff,Fin.val_rev,z,hj,hk]
    all_goals norm_num <;> omega
  rcases entry_choices (a:=a) s hf sw with good | good
  · exact ⟨w ∘ z,hw.comp zinj,fun i => wr _,fun h => (via_z s _).mpr (wc h),good⟩
  · exact ⟨v ∘ z,(hw.comp Fin.rev_injective).comp zinj,fun i => wr _,
      fun h => (via_z s _).mpr (reversed s (wc h)),good⟩

end SortedCircle



/-! Replace one whole level of a sorted labeling, retaining all earlier successes. -/
namespace SortedCircle
variable {V : Type} {R : Rel V} {n a b : ℕ}
variable {f : Fin n → V} {y : V → ℤ} {t : Fin n → ℤ}

def Cut (t : Fin n → ℤ) (a : ℕ) : Prop :=
  ∀ i j : Fin n, i.val < a → a ≤ j.val → t i < t j

def Clean (R : Rel V) (f : Fin n → V) (b : ℕ) : Prop :=
  ∀ i j : Fin n, i < j → (U j).val < b → ¬ R (f (L i)) (f (U i)) (f (L j)) (f (U j))

lemma next_cut (mon : Monotone t) (ha : Cut t a) (lt : a < n) :
    ∃ b, a < b ∧ b ≤ n ∧ Cut t b ∧
    ∀ i : Fin n, (a ≤ i.val ∧ i.val < b) ↔ t i = t ⟨a,lt⟩ := by
  let p : Fin n := ⟨a,lt⟩
  let S := Finset.univ.filter (fun j => t j = t p)
  have mem (j : Fin n) : j ∈ S ↔ t j = t p := by simp [S]
  have ne : S.Nonempty := ⟨p,(mem p).mpr rfl⟩
  let q := S.max' ne
  have eq := (mem q).mp (S.max'_mem ne)
  have high (i : Fin n) (gt : q < i) : t p < t i := by
    refine lt_of_le_of_ne (eq.ge.trans (mon gt.le)) ?_
    exact fun e => gt.not_ge (S.le_max' _ ((mem _).mpr e.symm))
  have le : a ≤ q.val := S.le_max' p ((mem p).mpr rfl)
  refine ⟨q.val + 1, by omega, by omega, ?_, ?_⟩
  · intro i j hi hj
    exact ((mon (show i ≤ q by omega)).trans eq.le).trans_lt (high j (by omega))
  · intro i
    constructor
    · rintro ⟨l,r⟩
      exact le_antisymm ((mon (show i ≤ q by omega)).trans eq.le) (mon (show p ≤ i from l))
    · intro e
      have iq : i ≤ q := S.le_max' i ((mem i).mpr e)
      refine ⟨?_, by omega⟩
      exact le_of_not_gt (fun h => (ha i p h le_rfl).ne e)

def shift {m : ℕ} (bd : a+m ≤ n) (i : Fin m) : Fin n :=
  ⟨a+i.val, by omega⟩

lemma transfer {m : ℕ} {g : Fin n → V} {w : Fin m → V} (bd : a+m ≤ n)
    (inside : ∀ i, g (shift bd i) = w i) (good : Zig R w)
    (i j : Fin n) (ij : i < j) (lo : a ≤ (L i).val) (hi : (U j).val < a+m)
    (h : R (g (L i)) (g (U i)) (g (L j)) (g (U j))) : False := by
  simp only [L,U] at lo hi
  let v : Fin m := ⟨i.val - a, by omega⟩
  let z : Fin m := ⟨j.val - a, by omega⟩
  have translate (k : Fin n) (k' : Fin m) (ik : i ≤ k) (kj : k ≤ j)
      (e : k'.val = k.val - a) :
      g (L k) = w (L k') ∧ g (U k) = w (U k') := by
    rw [← inside,← inside]
    constructor <;> apply congrArg g <;> simp only [Fin.ext_iff, shift, L, U] <;> omega
  obtain ⟨e1,e2⟩ := translate i v le_rfl ij.le rfl
  obtain ⟨e3,e4⟩ := translate j z ij.le le_rfl rfl
  rw [e1,e2,e3,e4] at h
  have e := congrArg Fin.val (good v z h)
  dsimp only [v,z] at e
  omega

lemma ranks (s : Sym R) (hn : 5 ≤ n) (hg : Function.Injective f)
    {i j : Fin n} (ij : i < j) (h : R (f (L i)) (f (U i)) (f (L j)) (f (U j))) :
    (L i).val < (L j).val ∧ (U i).val < (U j).val ∧
      (U i).val ≠ (L j).val ∧ (L i).val + 3 ≤ (U j).val := by
  have key := s.sep hg h
  simp only [Fin.ext_iff,L,U] at key ⊢
  omega

lemma preserve {m : ℕ} {g : Fin n → V} {w : Fin m → V}
    (s : Sym R) (hn : 5 ≤ n) (hg : Function.Injective g)
    (mon : Monotone t) (ca : Cut t a)
    (fixed : ∀ i : Fin n, i.val < a → g i = f i)
    (agrees : ∀ i j k l, R (g i) (g j) (g k) (g l) → t i + t j = t k + t l)
    (bd : a+m ≤ n) (inside : ∀ i, g (shift bd i) = w i)
    (entry : Entry R f a w) (good : 4 ≤ m → Zig R w)
    (old : Clean R f a) : Clean R g (a+m) := by
  intro i j ij hi h
  obtain ⟨l,r,mix,gap⟩ := ranks s hn hg ij h
  have sum := agrees _ _ _ _ h
  have ml := mon (show L i ≤ L j from l.le)
  have mr := mon (show U i ≤ U j from r.le)
  by_cases before : (U j).val < a
  · apply old i j ij before
    simp only [L,U] at l r before
    rw [← fixed (L i) (by unfold L; dsimp; omega), ← fixed (L j) (by unfold L; dsimp; omega),
        ← fixed (U i) (by unfold U; dsimp; omega), ← fixed (U j) (by unfold U; dsimp; omega)]
    exact h
  by_cases after : a ≤ (L i).val
  · exact transfer bd inside (good (by omega)) i j ij after hi h
  have x : (L j).val < a := by
    by_contra! c
    have := ca (L i) (L j) (by omega) c
    omega
  have y : a ≤ (U i).val := by
    by_contra! c
    have := ca (U i) (U j) c (by omega)
    omega
  have shape : (L i).val + 2 = a ∧ (L j).val + 1 = a ∧
      (U i).val = a ∧ (U j).val = a + 1 := by
    simp only [L,U] at x y l r ⊢
    omega
  obtain ⟨a1,a2,a3,a4⟩ := shape
  let u : Fin m := ⟨0,by omega⟩
  let v : Fin m := ⟨1,by omega⟩
  apply entry (L i) (L j) u v a1 a2 rfl rfl
  rw [← fixed (L i) (by omega),← fixed (L j) x, ← inside, ← inside,
      show shift bd u = U i by apply Fin.ext; dsimp only [shift,u]; omega,
      show shift bd v = U j by apply Fin.ext; dsimp only [shift,v]; omega]
  exact h

lemma advance (s : Sym R) (hn : 5 ≤ n)
    (sm : Smaller R n) (mon : Monotone t) (ca : Cut t a) (lt : a < n)
    (non : ¬ ∀ i j, t i = t j)
    (labels : ∀ i j k l, R i j k l → y i + y j = y k + y l)
    (hf : Function.Injective f) (ft : ∀ i, y (f i) = t i)
    (old : Clean R f a) :
    ∃ b, a < b ∧ b ≤ n ∧ Cut t b ∧
      ∃ g : Fin n → V, Function.Injective g ∧ (∀ i, y (g i) = t i) ∧ Clean R g b := by
  obtain ⟨b,ab,bn,cb,how⟩ := next_cut mon ca lt
  let m := b-a
  have am : a+m = b := by unfold m; omega
  have bd : a+m ≤ n := by omega
  have proper : m < n := by
    by_contra! h
    apply non
    intro i j
    exact ((how i).mp (by omega)).trans ((how j).mp (by omega)).symm
  have inj : Function.Injective (shift bd) := by
    intro i j e
    have := congrArg Fin.val e
    simp only [shift] at this
    omega
  obtain ⟨w,hw,wr,good,entry⟩ := level (a:=a) s hf sm proper (f ∘ shift bd) (hf.comp inj)
  let g : Fin n → V := fun i =>
    if h : a ≤ i.val ∧ i.val < b then w ⟨i.val-a, by omega⟩ else f i
  have inside (i : Fin m) : g (shift bd i) = w i := by
    have h : a ≤ (shift bd i).val ∧ (shift bd i).val < b := by
      dsimp only [shift]
      omega
    unfold g
    rw [dif_pos h]
    apply congrArg w
    simp only [Fin.ext_iff,shift]
    omega
  have fixed (i : Fin n) (hi : i.val < a) : g i = f i := by
    unfold g
    exact dif_neg (by omega)
  have gt (i : Fin n) : y (g i) = t i := by
    unfold g
    split
    next h =>
      obtain ⟨j,hj⟩ := wr ⟨i.val-a,by omega⟩
      rw [hj,Function.comp_apply,ft,(how _).mp (by dsimp only [shift]; omega), (how i).mp h]
    next => exact ft i
  have hg : Function.Injective g := by
    intro i j e
    have ee : t i = t j := (gt i).symm.trans ((congrArg y e).trans (gt j))
    unfold g at e
    split_ifs at e with hi hj hj
    · have := congrArg Fin.val (hw e)
      dsimp only at this
      omega
    · exact False.elim (hj ((how j).mpr (ee.symm.trans ((how i).mp hi))))
    · exact False.elim (hi ((how i).mpr (ee.trans ((how j).mp hj))))
    · exact hf e
  refine ⟨b,ab,bn,cb,g,hg,gt,?_⟩
  have agrees (i j k l : Fin n) (hr : R (g i) (g j) (g k) (g l)) :
      t i + t j = t k + t l := by
    simpa only [gt] using labels _ _ _ _ hr
  have better := preserve s hn hg mon ca fixed agrees bd inside entry good old
  rwa [am] at better

theorem complete (s : Sym R) (hn : 5 ≤ n)
    (sm : Smaller R n) (mon : Monotone t)
    (non : ¬ ∀ i j, t i = t j)
    (labels : ∀ i j k l, R i j k l → y i + y j = y k + y l)
    (initial : Fin n → V) (inj : Function.Injective initial) (ft : ∀ i, y (initial i) = t i) :
    ∃ g : Fin n → V, Function.Injective g ∧ Zig R g := by
  suffices aux : ∀ k : ℕ, ∀ a ≤ n, n - a = k → Cut t a →
      ∀ f : Fin n → V, Function.Injective f → (∀ i, y (f i) = t i) → Clean R f a →
      ∃ g : Fin n → V, Function.Injective g ∧ Zig R g by
    exact aux n 0 (by omega) (by omega) (fun _ _ h => by omega)
      initial inj ft (fun _ _ _ h => by omega)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a an key ca f hf ft' old
    rcases an.eq_or_lt with rfl | lt
    · refine ⟨f,hf,?_⟩
      intro i j h
      rcases lt_trichotomy i j with lt | eq | gt
      · exact False.elim (old i j lt (U j).isLt h)
      · exact eq
      · exact False.elim (old j i gt (U i).isLt ((s.2.1 _ _ _ _).mp h))
    · obtain ⟨b,ab,bn,cb,g,hg,gt,better⟩ :=
        advance s hn sm mon ca lt non labels hf ft' old
      exact ih (n-b) (by omega) b bn rfl cb g hg gt better

theorem rigidity : OMA.R_mo_363834_R1_H2_R2.H1 := by
  intro n hn D swap flip cross hit small y labels
  let R : Rel (Fin n) := fun a b c d => ((a,b),(c,d)) ∈ D
  have s : Sym R := ⟨swap, flip, cross⟩
  have sm : Smaller R n := small
  by_contra bad
  let π := Tuple.sort y
  have non : ¬ ∀ i j, (y ∘ π) i = (y ∘ π) j := by
    intro all
    apply bad
    intro i j
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using all (π.symm i) (π.symm j)
  have pairs (a b c e : Fin n) (h : R a b c e) :
      y a + y b = y c + y e := labels _ h
  obtain ⟨g,hg,ok⟩ := complete s hn sm (Tuple.monotone_sort y) non pairs π π.injective (fun _ => rfl)
  obtain ⟨p,hp⟩ := cyclic_of_zig s hg ok
  obtain ⟨i,j,ne,h⟩ := hit p
  exact ne (hp i j h)

end SortedCircle

theorem OMA.solution : OMA.R_mo_363834_R1_H2_R2.H1 := SortedCircle.rigidity
