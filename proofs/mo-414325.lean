import OMAStatements.S_mo_414325

/- Crux. With diagonal copying the two Frobenius slides identify
each input with the output. Copy preservation on the other hand
imposes single-valuedness, and discard preservation imposes totality. -/

open OMA.S_mo_414325 SetRel
noncomputable section
namespace Reading
variable {X Y Z W : Type*}

lemma swap (R : SetRel X Y) (S : SetRel Z W) :
    par R S ○ Function.graph Prod.swap = Function.graph Prod.swap ○ par S R := by
  apply Set.ext
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [SetRel.comp,par,Function.graph,Prod.exists,and_comm,and_left_comm,and_assoc]

lemma closed (R : SetRel (X × Y) Z) (T : SetRel W X) :
    Function.Bijective (bend (X := X) (Y := Y) (Z := Z)) ∧
    bend (par T SetRel.id ○ R) = T ○ bend R := by
  let e : SetRel (X × Y) Z ≃ SetRel X (Y × Z) :=
    { toFun := bend
      invFun := fun S => {p | p.1.1 ~[S] (p.1.2,p.2)}
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨e.bijective,?_⟩
  apply Set.ext
  rintro ⟨w,y,z⟩
  change (∃ p : X × Y, (w ~[T] p.1 ∧ y = p.2) ∧ p ~[R] z) ↔
    ∃ x, w ~[T] x ∧ (x,y) ~[R] z
  constructor
  · rintro ⟨⟨x,b⟩,⟨h,rfl⟩,k⟩
    exact ⟨x,h,k⟩
  · rintro ⟨x,h,k⟩
    exact ⟨(x,y),⟨h,rfl⟩,k⟩

lemma snakes (R : SetRel X Y) (S : SetRel Y X) :
    Snakes R S ↔ ∃ e : X ≃ Y, R = Function.graph e ∧ S = Function.graph e.symm := by
  constructor
  · rintro ⟨h,k⟩
    choose f hf using fun x => (h x x).mpr rfl
    choose g hg using fun y => (k y y).mpr rfl
    let e : X ≃ Y :=
      ⟨f,g,fun x => ((h _ _).mp ⟨_,(hf x).1,(hg _).1⟩).symm,
       fun y => ((k _ _).mp ⟨_,(hg y).1,(hf _).1⟩).symm⟩
    refine ⟨e,?_,?_⟩
    · apply Set.ext
      rintro ⟨x,y⟩
      change x ~[R] y ↔ f x = y
      exact ⟨fun a => (k _ _).mp ⟨x,(hf x).2,a⟩,by rintro rfl; exact (hf x).1⟩
    · apply Set.ext
      rintro ⟨y,x⟩
      change y ~[S] x ↔ g y = x
      exact ⟨fun a => (h _ _).mp ⟨y,(hg y).2,a⟩,by rintro rfl; exact (hg y).1⟩
  · rintro ⟨e,rfl,rfl⟩
    simp [Snakes]

lemma graph (m : SetRel (X × X) X) :
    Copies m ↔ ∃! f : X × X → X, Function.graph f = m := by
  rw [SetRel.exists_graph_eq_iff]
  constructor
  · rintro ⟨h,k⟩ p
    obtain ⟨x,hx⟩ := h p
    exact ⟨x,hx,fun y hy => ((k p y x).mpr ⟨hy,hx⟩).2⟩
  · intro h
    refine ⟨fun p => (h p).exists,?_⟩
    intro p u v
    exact ⟨by rintro ⟨a,rfl⟩; exact ⟨a,a⟩,fun a => ⟨a.1,(h p).unique a.1 a.2⟩⟩

lemma frob (m : SetRel (X × X) X) (e : Set X) :
    Frobenius m e ↔ m = matchRel X ∧ e = Set.univ := by
  constructor
  · rintro ⟨l,_,s⟩
    have H (x y z : X) (h : (x,y) ~[m] z) : x = z ∧ y = z :=
      ⟨((s x y z z).2.mp ⟨h,rfl⟩).1,((s x y z z).1.mp ⟨h,rfl⟩).2.symm⟩
    have diag (x : X) : x ∈ e ∧ (x,x) ~[m] x := by
      obtain ⟨a,ha,h⟩ := (l x x).mpr rfl
      obtain rfl := (H a x x h).1
      exact ⟨ha,h⟩
    refine ⟨?_,Set.eq_univ_of_forall (fun x => (diag x).1)⟩
    apply Set.ext
    rintro ⟨⟨x,y⟩,z⟩
    change (x,y) ~[m] z ↔ x = z ∧ y = z
    exact ⟨H x y z,by rintro ⟨rfl,rfl⟩; exact (diag _).2⟩
  · rintro ⟨rfl,rfl⟩
    simp only [Frobenius,matchRel,Set.mem_ofPred_eq,Set.mem_univ,true_and]
    grind

lemma filters (F : Set X → Set X) : Filters F ↔ ∃! C : Set X, ∀ A, F A = A ∩ C := by
  constructor
  · rintro ⟨hc,hu⟩
    have E (A : Set X) (x : X) : x ∈ F A ↔ x ∈ A ∧ x ∈ F {x} := by
      have ha : ⋃₀ ((fun y : X => ({y} : Set X)) '' A) = A := by ext; simp
      have h := hu ((fun y : X => ({y} : Set X)) '' A)
      rw [ha] at h
      rw [h,Set.mem_sUnion]
      constructor
      · rintro ⟨_,⟨_,⟨y,hy,rfl⟩,rfl⟩,hx⟩
        obtain rfl := Set.mem_singleton_iff.mp (hc _ hx)
        exact ⟨hy,hx⟩
      · rintro ⟨ha',hx⟩
        exact ⟨F {x},⟨{x},⟨x,ha',rfl⟩,rfl⟩,hx⟩
    refine ⟨F Set.univ,?_,?_⟩
    · intro A
      ext x
      rw [Set.mem_inter_iff,E A x,E Set.univ x]
      simp
    · intro C hC
      simpa using (hC Set.univ).symm
  · rintro ⟨C,h,_⟩
    refine ⟨fun A => by rw [h]; exact Set.inter_subset_left,?_⟩
    intro U
    ext x
    simp only [h,Set.mem_inter_iff,Set.mem_sUnion,Set.mem_image]
    constructor
    · rintro ⟨⟨A,hA,hx⟩,hc⟩
      exact ⟨A ∩ C,⟨A,hA,rfl⟩,hx,hc⟩
    · rintro ⟨_,⟨A,hA,rfl⟩,hx⟩
      exact ⟨⟨A,hA,hx.1⟩,hx.2⟩

end Reading

theorem OMA.solution : type_of% @OMA.S_mo_414325.main := by
  refine ⟨fun _ _ _ _ => Reading.swap,fun _ _ _ _ => Reading.closed,
    fun _ _ => Reading.snakes,?_,?_,?_,?_⟩
  · intro X Y cup cap h
    have e (x : X) : (cup ()).1 = x := congrArg Prod.fst (h x)
    exact ⟨fun x y => (e x).symm.trans (e y)⟩
  · intro X m
    refine ⟨Reading.graph m,Reading.frob m,?_⟩
    intro hc e hf
    obtain ⟨rfl,_⟩ := (Reading.frob m e).mp hf
    constructor
    intro x y
    obtain ⟨z,hz⟩ := hc.1 (x,y)
    exact hz.1.trans hz.2.symm
  · intro X
    refine ⟨(Reading.graph _).mpr ⟨_,rfl,fun _ e => Function.graph_injective e⟩,
      fun A B C => ⟨Set.inter_assoc A B C,Set.univ_inter A,Set.inter_univ A⟩,?_,?_,?_,?_⟩
    · intro Q
      constructor
      · intro h A B
        exact h A B (A ∩ B) (by ext; simp)
      · intro h A B C e
        exact (h A B).trans (e ▸ h A C).symm
    · intro A B C e
      constructor
      · intro h x hx
        have q : x ∈ A ∩ C := e ▸ (show x ∈ A ∩ B from ⟨hx,h hx⟩)
        exact q.2
      · intro h x hx
        have q : x ∈ A ∩ B := e.symm ▸ (show x ∈ A ∩ C from ⟨hx,h hx⟩)
        exact q.2
    · intro A B C e
      change (A ∩ B).Nonempty ↔ (A ∩ C).Nonempty
      rw [e]
    · intro A B R z
      constructor
      · rintro ⟨x,hx,y,hy,h⟩
        change x = z ∧ y = z at h
        rw [← h.1] at *
        exact ⟨hx,by rwa [← h.2]⟩
      · rintro ⟨ha,hb⟩
        exact ⟨z,ha,z,hb,rfl,rfl⟩
  · intro X F G
    refine ⟨Reading.filters F,?_⟩
    intro hf hg A
    obtain ⟨C,hC,_⟩ := (Reading.filters F).mp hf
    obtain ⟨D,hD,_⟩ := (Reading.filters G).mp hg
    rw [hC,hC,hC,hD,hD]
    constructor <;> ext <;> simp [and_assoc,and_comm,and_left_comm]
