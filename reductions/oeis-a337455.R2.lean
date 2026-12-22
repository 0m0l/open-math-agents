import OMAStatements.S_oeis_a337455

-- Reduction oeis-a337455.R2 of positive density for the image of n + Ω(n).
-- Credit: @vick33

open Finset
open OMA.S_oeis_a337455

namespace OMA.R_oeis_a337455_R2

open scoped Classical
/-- A positive fraction of odd sources are squarefree and in a central
window (elementary Turán second-moment bound and squarefree density). -/
def H1 : Prop := by
  classical
  exact
    let om := fun n : ℕ => n.primeFactors.card
    let output := fun n : ℕ => n+ArithmeticFunction.cardFactors n
    let center := fun x : ℕ => ⌊Real.log (Real.log x)⌋₊
    let rad := fun x A : ℕ => A*((center x).sqrt+1)
    let levels := fun x A : ℕ => Icc (center x-rad x A) (center x+rad x A)
    let good := fun x A : ℕ => (Ioc x (2*x)).filter (fun m => Odd m ∧ ArithmeticFunction.cardFactors m=om m ∧ om m ∈ levels x A ∧ output m ≤ 4*x)
    ∃ A C x₀ : ℕ, ∀ x ≥ x₀, x ≤ C*(good x A).card

/-- Tenenbaum's joint local upper estimate (JNT 182 (2018), Theorem 1)
on the two forms n,n+h, specialized to a central window. -/
def H2 : Prop := by
  classical
  exact
    let om := fun n : ℕ => n.primeFactors.card
    let center := fun x : ℕ => ⌊Real.log (Real.log x)⌋₊
    let rad := fun x A : ℕ => A*((center x).sqrt+1)
    let levels := fun x A : ℕ => Icc (center x-rad x A) (center x+rad x A)
    let cell := fun x h k l : ℕ => (Ioc x (2*x)).filter (fun m => om m=k ∧ om (m+h)=l)
    let weight := fun K h : ℕ => ⌈((h : ℝ)/Nat.totient h)^K⌉₊
    ∀ A : ℕ, ∃ K C x₀ : ℕ, ∀ x ≥ x₀, ∀ h : ℕ, 0<h → h ≤ 2*rad x A →
      Even h → ∀ k∈levels x A, ∀ l∈levels x A,
      (cell x h k l).card*(2*rad x A+1)^2 ≤ C*x*weight K h

/-- The arithmetic mean of any fixed power of h/φ(h) is bounded.
A convergent Euler product proves this inequality. -/
def H3 : Prop :=
  let weight := fun K h : ℕ => ⌈((h : ℝ)/Nat.totient h)^K⌉₊
  ∀ K : ℕ, ∃ B : ℕ, ∀ t : ℕ, (∑h∈Icc 1 t, weight K h) ≤ B*t

section
private theorem fiber_sum {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (g : α → β) (maps : ∀a∈s,g a∈t) :
    (∑v∈t,(s.filter (fun a => g a=v)).card)=s.card := by
  rw [sum_card_fiberwise_eq_card_filter]
  exact congrArg card (filter_eq_self.mpr maps)

private theorem energy (s : Finset ℕ) (g : ℕ→ℕ) :
    let pairs := fun (s : Finset ℕ) (g : ℕ→ℕ) => (s×ˢs).filter (fun u => g u.1=g u.2)
    s.card^2 ≤ (s.image g).card*(pairs s g).card := by
  classical
  intro pairs
  let F (v:ℕ) := s.filter (fun a => g a=v)
  let t := s.image g
  let P := pairs s g
  have one : (∑v∈t,(F v).card)=s.card := fiber_sum s t g (fun _ ha => mem_image_of_mem _ ha)
  have two : (∑v∈t,((F v).card)^2)=P.card := by
    have mem (u:ℕ×ℕ) (hu:u∈P) : g u.1∈t :=
      mem_image_of_mem _ (mem_product.mp (mem_filter.mp hu).1).1
    rw [←fiber_sum P t (fun u => g u.1) mem]
    apply sum_congr rfl
    intro v hv
    have he : P.filter (fun u => g u.1=v)=F v×ˢF v := by
      ext u
      simp only [P,pairs,F,mem_filter,mem_product]
      grind
    rw [he,card_product,pow_two]
  have h := sq_sum_le_card_mul_sum_sq (s:=t) (f:=fun i => (F i).card)
  rwa [one,two] at h

private theorem oriented (s : Finset ℕ) (g : ℕ→ℕ) :
    let pairs := fun (s : Finset ℕ) (g : ℕ→ℕ) => (s×ˢs).filter (fun u => g u.1=g u.2)
    let forward := fun (s : Finset ℕ) (g : ℕ→ℕ) => (s×ˢs).filter (fun u => u.1<u.2 ∧ g u.1=g u.2)
    (pairs s g).card ≤ s.card+2*(forward s g).card := by
  classical
  intro pairs forward
  let d := s.image (fun a => (a,a))
  let p := forward s g
  have sub : pairs s g ⊆ d ∪ p ∪ p.image Prod.swap := by
    rintro ⟨a,b⟩ h
    obtain ⟨ab,eq⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp ab
    rcases lt_trichotomy a b with h|h|h
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ab,h,eq⟩))
    · subst b
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ ha))
    · exact mem_union_right _ (mem_image.mpr ⟨(b,a),mem_filter.mpr
        ⟨mem_product.mpr ⟨hb,ha⟩,h,eq.symm⟩,rfl⟩)
  have h1 := card_le_card sub
  have h2 := card_union_le (d∪p) (p.image Prod.swap)
  have h3 := card_union_le d p
  have h4 : d.card ≤ s.card := card_image_le
  have h5 : (p.image Prod.swap).card ≤ p.card := card_image_le
  change _ ≤ s.card+2*p.card
  omega
private theorem pair_upper (A x K C B : ℕ) :
  let om := fun n : ℕ => n.primeFactors.card
  let f := fun n : ℕ => n+ArithmeticFunction.cardFactors n
  let center := fun x : ℕ => ⌊Real.log (Real.log x)⌋₊
  let rad := fun x A : ℕ => A*((center x).sqrt+1)
  let levels := fun x A : ℕ => Icc (center x-rad x A) (center x+rad x A)
  let good := fun x A : ℕ => (Ioc x (2*x)).filter (fun m => Odd m ∧ ArithmeticFunction.cardFactors m=om m ∧ om m ∈ levels x A ∧ f m ≤ 4*x)
  let cell := fun x h k l : ℕ => (Ioc x (2*x)).filter (fun m => om m=k ∧ om (m+h)=l)
  let weight := fun K h : ℕ => ⌈((h : ℝ)/Nat.totient h)^K⌉₊
  let forward := fun (s : Finset ℕ) (g : ℕ→ℕ) => (s×ˢs).filter (fun u => u.1<u.2 ∧ g u.1=g u.2)
  (∀h : ℕ, 0<h → h ≤ 2*rad x A → Even h →
      ∀ k∈levels x A, ∀ l∈levels x A,
        (cell x h k l).card*(2*rad x A+1)^2 ≤ C*x*weight K h) →
  (∀t : ℕ, (∑h∈Icc 1 t, weight K h) ≤ B*t) →
  (forward (good x A) f).card ≤ C*x*B := by
  classical
  intro om f center rad levels good cell weight forward joint avg
  let G := good x A
  let P := forward G f
  let J := levels x A
  let t := 2*rad x A
  let H := (Icc 1 t).filter Even
  let key (u : ℕ×ℕ) := (u.2-u.1,om u.1)
  have facts {u : ℕ×ℕ} (hu : u∈P) :
      u.1∈Ioc x (2*x) ∧ u.1<u.2 ∧ u.2-u.1∈H ∧ om u.1∈J ∧ om u.2∈J ∧
        om u.1=om u.2+(u.2-u.1) := by
    obtain ⟨hb,lt,eq⟩ := mem_filter.mp hu
    obtain ⟨ga,gb⟩ := mem_product.mp hb
    obtain ⟨ha,oa,ca,ja,_⟩ := mem_filter.mp ga
    obtain ⟨_,ob,cb,jb,_⟩ := mem_filter.mp gb
    dsimp [f] at eq
    rw [ca,cb] at eq
    have d := Nat.sub_add_cancel lt.le
    have H₁ := mem_Icc.mp ja
    have H₂ := mem_Icc.mp jb
    have wh : u.2-u.1 ≤ t := by dsimp [t];omega
    have ed : Even (u.2-u.1) := by
      obtain ⟨a,aa⟩ := oa
      obtain ⟨b,bb⟩ := ob
      exact ⟨b-a,by omega⟩
    exact ⟨ha,lt,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,wh⟩,ed⟩,ja,jb,by omega⟩
  have maps (u) (hu:u∈P) : key u∈H×ˢJ :=
    mem_product.mpr ⟨(facts hu).2.2.1,(facts hu).2.2.2.1⟩
  have fb (h:ℕ) (hh:h∈H) (k:ℕ) (hk:k∈J) :
      ((P.filter (fun u => key u=(h,k))).card)*(t+1)^2 ≤ C*x*weight K h := by
    let V := P.filter (fun u => key u=(h,k))
    have step {u} (hu:u∈V) : u.1∈cell x h k (k-h) ∧ u.2=u.1+h ∧ k-h∈J := by
      obtain ⟨hp,he⟩ := mem_filter.mp hu
      obtain ⟨xi,hi,_,_,U,eq⟩ := facts hp
      have ⟨dif,omk⟩ := Prod.mk.inj he
      have d : u.2=u.1+h := by omega
      have e : om u.2=k-h := by omega
      exact ⟨mem_filter.mpr ⟨xi,omk,by rw [←d,e]⟩,d,e ▸ U⟩
    by_cases non : V.Nonempty
    · obtain ⟨u,hu⟩ := non
      have hc : V.card ≤ (cell x h k (k-h)).card := card_le_card_of_injOn Prod.fst
        (fun _ hw => (step hw).1) (by
          intro a ha b hb eq
          apply Prod.ext eq
          have ha' := (step ha).2.1
          have hb' := (step hb).2.1
          omega)
      exact (Nat.mul_le_mul_right _ hc).trans (joint h (mem_Icc.mp (mem_filter.mp hh).1).1
        (mem_Icc.mp (mem_filter.mp hh).1).2 (mem_filter.mp hh).2 k hk (k-h) (step hu).2.2)
    · have he := not_nonempty_iff_eq_empty.mp non
      change V.card*_ ≤ _
      simp [he]
  have count := fiber_sum P (H×ˢJ) key maps
  have jbound : J.card ≤ t+1 := by
    change (Icc (center x-rad x A) (center x+rad x A)).card ≤ 2*rad x A+1
    rw [Nat.card_Icc]
    omega
  have wbound : (∑h∈H,weight K h) ≤ B*t :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans (avg t)
  have calcBound : P.card*(t+1)^2 ≤ C*x*B*(t+1)^2 := calc
    P.card*(t+1)^2 = ∑v∈H×ˢJ, ((P.filter (fun u => key u=v)).card)*(t+1)^2 := by
      rw [←sum_mul,count]
    _ ≤ ∑v∈H×ˢJ,C*x*weight K v.1 := by
      apply sum_le_sum
      rintro ⟨h,k⟩ hh
      exact fb h (mem_product.mp hh).1 k (mem_product.mp hh).2
    _ = J.card*(C*x)*(∑h∈H,weight K h) := by
      rw [sum_product]
      simp only [sum_const,nsmul_eq_mul]
      simp_rw [←Nat.mul_assoc]
      rw [←mul_sum]
      rfl
    _ ≤ (t+1)*(C*x)*(B*(t+1)) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ jbound) (wbound.trans (Nat.mul_le_mul_left _ (by omega)))
    _ = C*x*B*(t+1)^2 := by ring
  exact Nat.le_of_mul_le_mul_right calcBound (by positivity)
/-- X is bounded by an absolute multiple of the number of images in each
large dyadic window. The proof passes from the local sieve bound to the
linear collision count before using Cauchy–Schwarz. -/
theorem dyadic_image (h1 : H1) (h2 : H2) (h3 : H3) :
  let om := fun n : ℕ => n.primeFactors.card
  let f := fun n : ℕ => n+ArithmeticFunction.cardFactors n
  let center := fun x : ℕ => ⌊Real.log (Real.log x)⌋₊
  let rad := fun x A : ℕ => A*((center x).sqrt+1)
  let levels := fun x A : ℕ => Icc (center x-rad x A) (center x+rad x A)
  let good := fun x A : ℕ => (Ioc x (2*x)).filter (fun m => Odd m ∧ ArithmeticFunction.cardFactors m=om m ∧ om m ∈ levels x A ∧ f m ≤ 4*x)
    ∃ C x₀ A : ℕ, ∀x ≥ x₀, x ≤ C*((good x A).image f).card := by
  classical
  intro om f center rad levels good
  let pairs := fun (s : Finset ℕ) (g : ℕ→ℕ) => (s×ˢs).filter (fun u => g u.1=g u.2)
  let forward := fun (s : Finset ℕ) (g : ℕ→ℕ) => (s×ˢs).filter (fun u => u.1<u.2 ∧ g u.1=g u.2)
  obtain ⟨A,D,x₁,typ⟩ := h1
  obtain ⟨K,C,x₂,joint⟩ := h2 A
  obtain ⟨B,avg⟩ := h3 K
  refine ⟨D^2*(1+2*C*B),max 1 (max x₁ x₂),A,?_⟩
  intro x hx
  let S := good x A
  have goodX := typ x (by omega)
  have fwd := pair_upper A x K C B (joint x (by omega)) avg
  have orient := oriented S f
  have smax : S.card ≤ x := by
    have H := card_filter_le (Ioc x (2*x)) (fun m => Odd m ∧
      ArithmeticFunction.cardFactors m=om m ∧ om m∈levels x A ∧ f m ≤ 4*x)
    rw [Nat.card_Ioc] at H
    exact H.trans (by omega)
  change (forward S f).card ≤ _ at fwd
  have emax : (pairs S f).card ≤ (1+2*C*B)*x := calc
    _ ≤ S.card+2*(forward S f).card := orient
    _ ≤ x+2*(C*x*B) := Nat.add_le_add smax (Nat.mul_le_mul_left _ fwd)
    _ = _ := by ring
  have chain : x*x ≤ ((D^2*(1+2*C*B))*(S.image f).card)*x := calc
    x*x ≤ (D*S.card)*(D*S.card) := Nat.mul_le_mul goodX goodX
    _ = D^2*S.card^2 := by ring
    _ ≤ D^2*((S.image f).card*(pairs S f).card) := Nat.mul_le_mul_left _ (energy S f)
    _ ≤ D^2*((S.image f).card*((1+2*C*B)*x)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ emax)
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right chain (by omega)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a337455.main := by
  classical
  let om := fun n : ℕ => n.primeFactors.card
  let f := fun n : ℕ => n+ArithmeticFunction.cardFactors n
  let center := fun x : ℕ => ⌊Real.log (Real.log x)⌋₊
  let rad := fun x A : ℕ => A*((center x).sqrt+1)
  let levels := fun x A : ℕ => Icc (center x-rad x A) (center x+rad x A)
  let good := fun x A : ℕ => (Ioc x (2*x)).filter (fun m => Odd m ∧ ArithmeticFunction.cardFactors m=om m ∧ om m ∈ levels x A ∧ f m ≤ 4*x)
  intro h1 h2 h3
  obtain ⟨C,x₀,A,h⟩ := dyadic_image h1 h2 h3
  let D := C+x₀+1
  refine ⟨(4*D:ℕ),?_⟩
  intro n hn
  let x := D*n
  have hx : x₀ ≤ x := by dsimp [x,D];nlinarith
  have lx := h x hx
  have enough : n ≤ ((good x A).image f).card := by
    by_contra! hne
    have hmul := Nat.mul_le_mul_left C hne.le
    have absorb : x ≤ C*n := (show x ≤ C*((good x A).image f).card from lx).trans hmul
    dsimp [x,D] at absorb
    nlinarith only [absorb,hn,Nat.zero_le (x₀*n)]
  have maps : (good x A).image f ⊆ (range (4*x+1)).filter InSeq := by
    intro v hv
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hv
    obtain ⟨mb,_,_,_,out⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),m,by have := (mem_Ioc.mp mb).1;omega,rfl⟩
  have hcnt := enough.trans (card_le_card maps)
  rw [←Nat.count_eq_card_filter_range] at hcnt
  have kth : a n ≤ 4*x := by
    change Nat.nth InSeq (n-1) ≤ 4*x
    by_contra! hj
    have hh := Nat.le_nth_of_count_le (show 4*x+1 ≤ Nat.nth InSeq (n-1) by omega)
    omega
  have hv : a n ≤ (4*D)*n := by simpa [x,Nat.mul_assoc] using kth
  exact_mod_cast hv

end
end OMA.R_oeis_a337455_R2
