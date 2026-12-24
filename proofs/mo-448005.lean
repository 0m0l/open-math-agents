import OMAStatements.S_mo_448005
import Mathlib

-- Problem: mo-448005
-- Upstream: https://mathoverflow.net/questions/448005
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_448005
open OMA.S_mo_448005
variable {G D : List Form} {a b : Form} {W : Type} {M : KripkeModel W} {w v : W}

lemma mono (h : M.le w v) (p : Forces M w a) : Forces M v a := by
  induction a with
  | var n => exact M.val_mono w v h n p
  | bot => exact p
  | and _ _ i j => exact ⟨i p.1, j p.2⟩
  | or _ _ i j => exact Or.imp i j p
  | imp _ _ _ _ => exact fun u hu => p u (M.le_trans _ _ _ h hu)

lemma sound (p : IPCProv G a) (H : ∀ x ∈ G, Forces M w x) : Forces M w a := by
  induction p generalizing w with
  | ax h => exact H _ h
  | botE _ i => exact False.elim (i H)
  | andI _ _ i j => exact ⟨i H,j H⟩
  | andEL _ i => exact (i H).1
  | andER _ i => exact (i H).2
  | orIL _ i => exact Or.inl (i H)
  | orIR _ i => exact Or.inr (i H)
  | orE _ _ _ i j k =>
    rcases i H with l|r
    · exact j (List.forall_mem_cons.mpr ⟨l,H⟩)
    · exact k (List.forall_mem_cons.mpr ⟨r,H⟩)
  | impI _ i =>
    exact fun u hu e => i (List.forall_mem_cons.mpr ⟨e,fun x hx => mono hu (H x hx)⟩)
  | impE _ _ i j => exact i H w (M.le_refl w) (j H)

lemma weak (p : IPCProv G a) (s : G ⊆ D) : IPCProv D a := by
  induction p generalizing D with
  | ax h => exact .ax (s h)
  | botE _ i => exact .botE (i s)
  | andI _ _ i j => exact .andI (i s) (j s)
  | andEL _ i => exact .andEL (i s)
  | andER _ i => exact .andER (i s)
  | orIL _ i => exact .orIL (i s)
  | orIR _ i => exact .orIR (i s)
  | orE _ _ _ i j k => exact .orE (i s) (j (List.cons_subset_cons _ s)) (k (List.cons_subset_cons _ s))
  | impI _ i => exact .impI (i (List.cons_subset_cons _ s))
  | impE _ _ i j => exact .impE (i s) (j s)

lemma grow (U : List Form) (h : ¬ IPCProv G a) :
    ∃ D, G ⊆ D ∧ ¬ IPCProv D a ∧ ∀ x ∈ U, x ∈ D ∨ IPCProv (x :: D) a := by
  induction U generalizing G with
  | nil => exact ⟨G, List.Subset.refl _, h, by simp⟩
  | cons x xs ih =>
    by_cases e : IPCProv (x :: G) a
    · obtain ⟨D,s,n,t⟩ := ih h
      exact ⟨D,s,n,List.forall_mem_cons.mpr ⟨Or.inr (weak e (List.cons_subset_cons _ s)),t⟩⟩
    · obtain ⟨D,s,n,t⟩ := ih e
      exact ⟨D,fun _ m => s (List.mem_cons_of_mem _ m),n,
        List.forall_mem_cons.mpr ⟨Or.inl (s List.mem_cons_self),t⟩⟩

def Prime (U G : List Form) : Prop :=
  ¬ IPCProv G .bot ∧ ∀ x ∈ U, ∀ y ∈ U, IPCProv G (.or x y) → IPCProv G x ∨ IPCProv G y

lemma extend (U : List Form) (h : ¬ IPCProv G a) :
    ∃ D, G ⊆ D ∧ ¬ IPCProv D a ∧ Prime U D := by
  obtain ⟨D,s,n,t⟩ := grow U h
  refine ⟨D,s,n,fun p => n (.botE p),?_⟩
  intro x hx y hy p
  rcases t x hx with l|l
  · exact Or.inl (.ax l)
  rcases t y hy with r|r
  · exact Or.inr (.ax r)
  exact (n (.orE p l r)).elim

abbrev World (U : List Form) := {G // Prime U G}
def model (U : List Form) : KripkeModel (World U) where
  le u z := u.val ⊆ z.val
  le_refl _ := List.Subset.refl _
  le_trans _ _ _ h k := List.Subset.trans h k
  val u n := IPCProv u.val (.var n)
  val_mono _ _ h _ p := weak p h

def sub : Form → List Form
  | .var n => [.var n]
  | .bot => [.bot]
  | .and x y | .or x y | .imp x y => x :: y :: (sub x ++ sub y)

lemma truth {U : List Form} (u : World U) (h : sub a ⊆ U) :
    Forces (model U) u a ↔ IPCProv u.val a := by
  induction a generalizing u with
  | var => rfl
  | bot => exact iff_of_false id u.property.1
  | and x y i j =>
    simp only [sub, List.cons_subset, List.append_subset] at h
    rw [Forces, i u h.2.2.1, j u h.2.2.2]
    exact ⟨fun p => .andI p.1 p.2, fun p => ⟨.andEL p,.andER p⟩⟩
  | or x y i j =>
    simp only [sub, List.cons_subset, List.append_subset] at h
    rw [Forces, i u h.2.2.1, j u h.2.2.2]
    exact ⟨Or.rec IPCProv.orIL IPCProv.orIR, u.property.2 x h.1 y h.2.1⟩
  | imp x y i j =>
    simp only [sub, List.cons_subset, List.append_subset] at h
    rw [Forces]
    constructor
    · intro p
      apply IPCProv.impI
      by_contra n
      obtain ⟨D,s,e,t⟩ := extend U n
      let z : World U := ⟨D,t⟩
      exact e ((j z h.2.2.2).mp (p z (fun _ m => s (List.mem_cons_of_mem _ m))
        ((i z h.2.2.1).mpr (.ax (s List.mem_cons_self)))))
    · intro p z hz q
      exact (j z h.2.2.2).mpr (.impE (weak p hz) ((i z h.2.2.1).mp q))

lemma complete (p : ∀ (W : Type) (M : KripkeModel W) (w : W),
    (∀ x ∈ G, Forces M w x) → Forces M w a) : IPCProv G a := by
  by_contra n
  let U := sub a ++ G.flatMap sub
  obtain ⟨D,s,e,t⟩ := extend U n
  let z : World U := ⟨D,t⟩
  apply e
  apply (truth z (a := a) (fun _ m => List.mem_append_left _ m)).mp
  apply p
  intro x hx
  exact (truth z (a := x) (fun _ m =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,m⟩))).mpr (.ax (s hx))

def classicalVal (f : Nat → Prop) : Form → Prop
  | .var n => f n
  | .bot => False
  | .and x y => classicalVal f x ∧ classicalVal f y
  | .or x y => classicalVal f x ∨ classicalVal f y
  | .imp x y => classicalVal f x → classicalVal f y

lemma classicalSound (p : CPCProv G a) {f : Nat → Prop}
    (H : ∀ x ∈ G, classicalVal f x) : classicalVal f a := by
  induction p with
  | ax h => exact H _ h
  | dne _ i => exact Classical.byContradiction (i H)
  | andI _ _ i j => exact ⟨i H,j H⟩
  | andEL _ i => exact (i H).1
  | andER _ i => exact (i H).2
  | orIL _ i => exact Or.inl (i H)
  | orIR _ i => exact Or.inr (i H)
  | orE _ _ _ i j k =>
    rcases i H with l|r
    · exact j (List.forall_mem_cons.mpr ⟨l,H⟩)
    · exact k (List.forall_mem_cons.mpr ⟨r,H⟩)
  | impI _ i => exact fun e => i (List.forall_mem_cons.mpr ⟨e,H⟩)
  | impE _ _ i j => exact i H (j H)

lemma toCweak (p : IPCProv G a) (s : G ⊆ D) : CPCProv D a := by
  induction p generalizing D with
  | ax h => exact .ax (s h)
  | botE _ i => exact .dne (.impI (i (fun _ m => List.mem_cons_of_mem _ (s m))))
  | andI _ _ i j => exact .andI (i s) (j s)
  | andEL _ i => exact .andEL (i s)
  | andER _ i => exact .andER (i s)
  | orIL _ i => exact .orIL (i s)
  | orIR _ i => exact .orIR (i s)
  | orE _ _ _ i j k => exact .orE (i s) (j (List.cons_subset_cons _ s)) (k (List.cons_subset_cons _ s))
  | impI _ i => exact .impI (i (List.cons_subset_cons _ s))
  | impE _ _ i j => exact .impE (i s) (j s)

def Fixed (M : KripkeModel W) (w : W) (U : List Form) (f : Nat → Prop) :=
  ∀ n, Form.var n ∈ U → ∀ v, M.le w v → (M.val v n ↔ f n)

lemma settle (M : KripkeModel W) (w : W) (U : List Form) :
    ∃ v, M.le w v ∧ Fixed M v U (M.val v) := by
  induction U generalizing w with
  | nil => exact ⟨w,M.le_refl _,by simp [Fixed]⟩
  | cons x xs ih =>
    obtain ⟨v,h,t⟩ := ih w
    have step : ∃ z, M.le v z ∧ ∀ u, M.le z u → (Forces M u x ↔ Forces M z x) := by
      by_cases e : ∃ z, M.le v z ∧ Forces M z x
      · obtain ⟨z,k,p⟩ := e
        exact ⟨z,k,fun _ l => iff_of_true (mono l p) p⟩
      · exact ⟨v,M.le_refl _,fun u k =>
          ⟨fun p => (e ⟨u,k,p⟩).elim,mono k⟩⟩
    obtain ⟨z,k,q⟩ := step
    refine ⟨z,M.le_trans _ _ _ h k,?_⟩
    intro n hn u l
    rcases List.mem_cons.mp hn with rfl|m
    · exact q u l
    · exact (t n m u (M.le_trans _ _ _ k l)).trans (t n m z k).symm

lemma evalAt {U : List Form} {f : Nat → Prop} (d : Fixed M w U f)
    (h : sub a ⊆ U) (k : M.le w v) : Forces M v a ↔ classicalVal f a := by
  induction a generalizing v with
  | var n => exact d n (h (by simp [sub])) v k
  | bot => rfl
  | and x y i j =>
    simp only [sub, List.cons_subset, List.append_subset] at h
    exact and_congr (i h.2.2.1 k) (j h.2.2.2 k)
  | or x y i j =>
    simp only [sub, List.cons_subset, List.append_subset] at h
    exact or_congr (i h.2.2.1 k) (j h.2.2.2 k)
  | imp x y i j =>
    simp only [sub, List.cons_subset, List.append_subset] at h
    constructor
    · exact fun p q => (j h.2.2.2 k).mp (p v (M.le_refl _) ((i h.2.2.1 k).mpr q))
    · intro p z l q
      have r := M.le_trans _ _ _ k l
      exact (j h.2.2.2 r).mpr (p ((i h.2.2.1 r).mp q))

lemma translated (f : Nat → Prop) (a : Form) :
    classicalVal f (negTrans a) ↔ classicalVal f a := by
  induction a <;> simp_all [negTrans, Form.neg, classicalVal]
  tauto

lemma dense (p : CPCProv G a) (T : Form → Form)
    (e : ∀ f x, classicalVal f (T x) ↔ classicalVal f x)
    (H : ∀ x ∈ G, Forces M w (T x)) :
    ∃ v, M.le w v ∧ Forces M v (T a) := by
  let U := sub (T a) ++ G.flatMap (fun x => sub (T x))
  obtain ⟨v,k,d⟩ := settle M w U
  refine ⟨v,k,?_⟩
  apply (evalAt d (a := T a) (fun _ m => List.mem_append_left _ m) (M.le_refl _)).mpr
  apply (e _ _).mpr
  apply classicalSound p
  intro x hx
  exact (e _ _).mp ((evalAt d (a := T x) (fun _ m =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,m⟩)) (M.le_refl _)).mp (mono k (H x hx)))

def Stable (M : KripkeModel W) (a : Form) :=
  ∀ w, (∀ v, M.le w v → ∃ z, M.le v z ∧ Forces M z a) → Forces M w a

lemma stableImp (s : Stable M b) : Stable M (.imp a b) := by
  intro w h v k p
  apply s
  intro u l
  obtain ⟨z,r,q⟩ := h u (M.le_trans _ _ _ k l)
  exact ⟨z,r,q z (M.le_refl _) (mono (M.le_trans _ _ _ l r) p)⟩

lemma stableBot (M : KripkeModel W) : Stable M .bot := by
  intro w h
  obtain ⟨_,_,p⟩ := h w (M.le_refl _)
  exact p

lemma stableN (M : KripkeModel W) (a : Form) : Stable M (negTrans a) := by
  induction a with
  | var _ => exact stableImp (stableBot M)
  | bot => exact stableBot M
  | and _ _ i j =>
    intro w h
    constructor
    · apply i
      intro v k
      obtain ⟨z,l,p⟩ := h v k
      exact ⟨z,l,p.1⟩
    · apply j
      intro v k
      obtain ⟨z,l,p⟩ := h v k
      exact ⟨z,l,p.2⟩
  | or _ _ _ _ => exact stableImp (stableBot M)
  | imp _ _ _ j => exact stableImp j

lemma explodeA (p : IPCProv G a) (x : Form) : IPCProv G (aTrans a x) := by
  induction x generalizing G with
  | var _ => exact .orIR p
  | bot => exact p
  | and _ _ i j => exact .andI (i p) (j p)
  | or _ _ i _ => exact .orIL (i p)
  | imp _ _ _ j => exact .impI (j (weak p (fun _ m => List.mem_cons_of_mem _ m)))

lemma friedman (A : Form) (p : IPCProv G a) :
    IPCProv (G.map (aTrans A)) (aTrans A a) := by
  induction p with
  | ax h => exact .ax (List.mem_map_of_mem h)
  | botE _ i => exact explodeA (a := A) i _
  | andI _ _ i j => exact .andI i j
  | andEL _ i => exact .andEL i
  | andER _ i => exact .andER i
  | orIL _ i => exact .orIL i
  | orIR _ i => exact .orIR i
  | orE _ _ _ i j k => exact .orE i j k
  | impI _ i => exact .impI i
  | impE _ _ i j => exact .impE i j

end OMA.Aux_mo_448005

open OMA.S_mo_448005 OMA.Aux_mo_448005

theorem OMA.solution : type_of% @OMA.S_mo_448005.main := by
  refine ⟨fun _ _ => ⟨fun p _ _ _ h => sound p h, complete⟩, ?_, ?_, ?_, fun A _ _ => friedman A⟩
  · intro G a p
    apply complete
    intro W M w h
    apply stableN M a
    intro v k
    exact dense p negTrans translated (fun x hx => mono k (h _ (List.mem_map_of_mem hx)))
  · intro a
    constructor
    · intro p
      apply complete
      intro W M w _ v _ q
      obtain ⟨z,k,r⟩ := dense (M := M) (w := v) p id (fun _ _ => Iff.rfl) (by simp)
      exact q z k r
    · exact fun p => .dne (toCweak p (List.Subset.refl _))
  · intro G
    constructor
    · intro p
      apply complete
      intro W M w h
      obtain ⟨_,_,q⟩ := dense (M := M) (w := w) p id (fun _ _ => Iff.rfl) h
      exact q
    · exact fun p => toCweak p (List.Subset.refl _)
