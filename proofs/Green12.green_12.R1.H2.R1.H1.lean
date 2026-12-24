import OMAReductions.R_Green12_green_12_R1_H2_R1
/-!
# A common rectangle estimate for Green's Möbius ladder
Credit: @kumagi. Developed while working on the low-energy sibling.

Choose two ordered rungs at distance two in the 5-cycle of rungs. Their
common neighbours are the edges of a bipartite graph in an a by b box.
For the short path choose any of its r edges. For the long path any
ordered rectangle works, so there are at least r^4/(a b)^2 choices when
the box is nonempty. This counts a subset of the desired tuples.

Summing over rung pairs gives ∑(a+b) = 2 N |B|^4 and ∑r ≥ N E²/|B|
by Cauchy–Schwarz on the rung degrees. A homogeneous fifth-power
inequality (also valid for empty boxes) gives |B|^21 V ≥ N E^10.
-/


namespace GreenRungs
open Finset

lemma young5 (u v : ℕ) : 5*u*v^4 ≤ u^5 + 4*v^5 := by
  have h := mul_nonneg (sq_nonneg ((u:ℤ)-v))
    (show 0 ≤ (u:ℤ)^3 + 2*u^2*v + 3*u*v^2 + 4*(v:ℤ)^3 by positivity)
  have l : 5*(u:ℤ)*v^4 ≤ (u:ℤ)^5 + 4*(v:ℤ)^5 := by linarith only [h]
  exact_mod_cast l

lemma local5 (r a b w D T : ℕ) (hr : r^4 ≤ a^2*b^2*w) :
    5*(2*r)*T*D^4 ≤ 2*(r*w)*T^5 + 4*(a+b)*D^5 := by
  have am : 4*a*b ≤ (a+b)^2 := by nlinarith [sq_nonneg ((a:ℤ)-b)]
  have x : (2*r)^4 ≤ (a+b)^4*w := calc
    _ = 16*r^4 := by ring
    _ ≤ 16*(a^2*b^2*w) := Nat.mul_le_mul_left _ hr
    _ = (4*a*b)^2*w := by ring
    _ ≤ ((a+b)^2)^2*w := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left am _)
    _ = _ := by ring
  by_cases z : a+b=0
  · rw [z] at x
    have : r=0 := by by_contra! h; have := pow_pos (show 0 < 2*r by omega) 4; norm_num at x; omega
    simp [this]
  apply Nat.le_of_mul_le_mul_left (c:=(a+b)^4) _ (by positivity)
  calc
    _ = 5*(2*r*T)*((a+b)*D)^4 := by ring
    _ ≤ (2*r*T)^5+4*((a+b)*D)^5 := young5 _ _
    _ = (2*r)^4 * (2*r*T^5) + 4*((a+b)*D)^5 := by ring
    _ ≤ ((a+b)^4*w) * (2*r*T^5) + 4*((a+b)*D)^5 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ x) _
    _ = _ := by ring

lemma aggregate {ι : Type} (I : Finset ι) (r a b w : ι → ℕ)
    (h : ∀ i ∈ I, (r i)^4 ≤ (a i)^2*(b i)^2*w i) :
    (2*∑ i ∈ I, r i)^5 ≤ (∑ i ∈ I, (a i + b i))^4 * (2*∑ i ∈ I, r i*w i) := by
  let D := 2*∑ i ∈ I, r i
  let T := ∑ i ∈ I, (a i+b i)
  let W := 2*∑ i ∈ I, r i*w i
  have l : 5*D*T*D^4 ≤ W*T^5 + 4*T*D^5 := by
    have v := sum_le_sum (s:=I) (fun i hi => local5 _ _ _ _ D T (h i hi))
    simp only [sum_add_distrib,←sum_mul,←mul_sum] at v
    dsimp [D,T,W] at *
    simpa only [sum_add_distrib] using v
  by_cases z : T = 0
  · have ez : ∀ i ∈ I, a i+b i=0 := sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _) |>.mp z
    have er : ∀ i ∈ I, r i=0 := by
      intro i hi
      have x := h i hi
      have y := ez i hi
      rw [show a i=0 by omega] at x
      simpa using x
    rw [sum_eq_zero er]
    simp
  change D^5 ≤ T^4*W
  apply Nat.le_of_mul_le_mul_left (c:=T) _ (by omega)
  nlinarith only [l]


lemma cs {ι : Type} (I : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ I, f i)^2 ≤ I.card * ∑ i ∈ I, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq I (fun _ => 1) f

lemma pairs {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (p : ι → κ → Prop) [∀ i, DecidablePred (p i)] :
    (∑ z ∈ I ×ˢ I, (J.filter fun y => p z.1 y ∧ p z.2 y).card) =
      ∑ y ∈ J, (I.filter fun x => p x y).card ^ 2 := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sq,sum_product,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases h : p x y <;> simp [h]

lemma slices {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (p : ι → κ → Prop) [∀ i, DecidablePred (p i)] :
    ((I ×ˢ J).filter fun z => p z.1 z.2).card =
      ∑ i ∈ I, (J.filter fun j => p i j).card := by
  simp only [card_filter,sum_product]

variable {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]

omit [Fintype K] in
lemma box4 (B U W : Finset K) :
    (((U ×ˢ W).filter fun z => z.1+z.2 ∈ B).card)^4 ≤ U.card^2 * W.card^2 *
      ((((U ×ˢ U) ×ˢ (W ×ˢ W)).filter fun z => z.1.1+z.2.1 ∈ B ∧ z.1.2+z.2.1 ∈ B ∧
       z.1.1+z.2.2 ∈ B ∧ z.1.2+z.2.2 ∈ B).card) := by
  let L := fun w : K => (U.filter fun u => u+w ∈ B).card
  let H := fun z : K × K => (W.filter fun w => z.1+w ∈ B ∧ z.2+w ∈ B).card
  have h := cs W L
  have k := cs (U ×ˢ U) H
  have m : (∑ z ∈ U ×ˢ U, H z) = ∑ w ∈ W, L w^2 :=
    pairs U W (fun u w => u+w ∈ B)
  have n : ((U ×ˢ W).filter fun z => z.1+z.2 ∈ B).card = ∑ w ∈ W, L w := by
    simp only [L,card_filter,sum_product]
    rw [sum_comm]
  have c : ((((U ×ˢ U) ×ˢ (W ×ˢ W)).filter fun z => z.1.1+z.2.1 ∈ B ∧ z.1.2+z.2.1 ∈ B ∧
       z.1.1+z.2.2 ∈ B ∧ z.1.2+z.2.2 ∈ B).card) = ∑ z ∈ U ×ˢ U, H z^2 := by
    simp only [card_filter,sum_product]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    simp only [H,card_filter,sq,sum_mul]
    apply sum_congr rfl
    intro w _
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    by_cases a : u+w ∈ B <;> by_cases b : v+w ∈ B <;> simp [a,b]
  rw [n,c]
  rw [←m] at h
  rw [card_product,←sq] at k
  calc
    _ = ((∑ w ∈ W, L w)^2)^2 := by ring
    _ ≤ (W.card * ∑ z ∈ U ×ˢ U, H z)^2 := Nat.pow_le_pow_left h _
    _ = W.card^2 * (∑ z ∈ U ×ˢ U, H z)^2 := mul_pow ..
    _ ≤ W.card^2 * (U.card^2 * ∑ z ∈ U ×ˢ U, H z^2) := Nat.mul_le_mul_left _ k
    _ = _ := by ring

lemma sizes (B : Finset K) :
    let S := (univ : Finset (K × K)).filter fun e => e.1 + e.2 ∈ B
    S.card = Fintype.card K * B.card ∧
    (∀ x : K, (S.filter fun e => x + e.2 ∈ B).card = B.card^2) ∧
    (∀ y : K, (S.filter fun e => e.1 + y ∈ B).card = B.card^2) := by
  intro S
  refine ⟨?_,?_,?_⟩
  · rw [←card_univ,←card_product]
    refine card_bij' (fun e _ => (e.1,e.1+e.2)) (fun z _ => (z.1,z.2-z.1)) ?_ ?_ ?_ ?_
    · simp [S]
    · simp [S]
    · simp
    · simp
  · intro x
    rw [sq,←card_product]
    refine card_bij' (fun e _ => (e.1+e.2,x+e.2)) (fun z _ => (z.1-(z.2-x),z.2-x)) ?_ ?_ ?_ ?_
    · simp [S]
    · simp [S]
    · simp
    · simp
  · intro y
    rw [sq,←card_product]
    refine card_bij' (fun e _ => (e.1+e.2,e.1+y)) (fun z _ => (z.2-y,z.1-(z.2-y))) ?_ ?_ ?_ ?_
    · simp [S]
    · simp [S]
    · simp
    · simp

lemma edges_energy (B : Finset K) :
    let S := (univ : Finset (K × K)).filter fun e => e.1 + e.2 ∈ B
    let P := fun e f : K × K => e.1+f.2 ∈ B ∧ f.1+e.2 ∈ B
    (∑ e ∈ S, (S.filter fun f => P f e).card) =
      Fintype.card K * ∑ z : K, (((B ×ˢ B).filter (fun t => t.1 - t.2 = z)).card)^2 := by
  intro S P
  let D := fun z : K => (B ×ˢ B).filter (fun t => t.1 - t.2 = z)
  let Q := (univ : Finset K) ×ˢ (univ.sigma fun z => D z ×ˢ D z)
  have cq : Q.card = Fintype.card K * ∑ z : K, (D z).card^2 := by
    simp [Q,card_product,card_sigma,sq]
  change _ = Fintype.card K * ∑ z : K, (D z).card^2
  rw [←cq,← slices S S (fun e f => P f e)]
  refine card_bij'
    (fun t _ => (t.1.1,⟨t.1.1-t.2.1,((t.1.1+t.1.2,t.2.1+t.1.2),(t.1.1+t.2.2,t.2.1+t.2.2))⟩))
    (fun q _ => ((q.1,q.2.2.1.1-q.1),(q.1-q.2.1,q.2.2.2.1-q.1))) ?_ ?_ ?_ ?_
  · intro t ht
    simp [S,P] at ht
    simp [Q,D]
    tauto
  · rintro ⟨x,z,⟨a,b⟩,c,d⟩ h
    simp [Q,D] at h
    obtain ⟨⟨⟨ha,hb⟩,e⟩,⟨⟨hc,hd⟩,f⟩⟩ := h
    have u : x-z+(a-x)=b := by rw [←e]; abel
    have v : x-z+(c-x)=d := by rw [←f]; abel
    simp [P,S,u,v,ha,hb,hc,hd]
  · simp
  · rintro ⟨x,z,⟨a,b⟩,c,d⟩ h
    simp [Q,D] at h
    obtain ⟨⟨_,e⟩,⟨_,f⟩⟩ := h
    have u : x-z+(a-x)=b := by rw [←e]; abel
    have v : x-z+(c-x)=d := by rw [←f]; abel
    simp [u,v]

set_option maxHeartbeats 1000000 in
lemma embedded (B : Finset K) :
  let S := (univ : Finset (K × K)).filter fun e => e.1 + e.2 ∈ B
  let I := S ×ˢ S
  let U := fun t : (K × K) × (K × K) =>
    univ.filter fun x : K => x+t.1.2 ∈ B ∧ x+t.2.2 ∈ B
  let W := fun t : (K × K) × (K × K) =>
    univ.filter fun y : K => t.1.1+y ∈ B ∧ t.2.1+y ∈ B
  let R := fun t => ((U t ×ˢ W t).filter fun z => z.1+z.2 ∈ B)
  let F := fun t => (((U t ×ˢ U t) ×ˢ (W t ×ˢ W t)).filter fun z =>
    z.1.1+z.2.1 ∈ B ∧ z.1.2+z.2.1 ∈ B ∧ z.1.1+z.2.2 ∈ B ∧ z.1.2+z.2.2 ∈ B)
  ∑ t ∈ I, (R t).card * (F t).card ≤ (univ.filter (fun t : (Fin 5 → K) × (Fin 5 → K) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i+1, i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ B)).card := by
  intro S I U W R F
  let Q := I.sigma fun t => R t ×ˢ F t
  let φ : (Σ _ : (K × K) × (K × K), (K × K) × (K × K) × (K × K)) →
      (Fin 5 → K) × (Fin 5 → K) := fun q =>
    (![q.1.1.1,q.2.1.1,q.1.2.1,q.2.2.1.1,q.2.2.1.2],
     ![q.2.2.2.2,q.1.1.2,q.2.1.2,q.1.2.2,q.2.2.2.1])
  have inj : Function.Injective φ := by
    let ψ : ((Fin 5 → K) × (Fin 5 → K)) →
        (Σ _ : (K × K) × (K × K), (K × K) × (K × K) × (K × K)) :=
      fun t => ⟨((t.1 0,t.2 1),(t.1 2,t.2 3)),(t.1 1,t.2 2),(t.1 3,t.1 4),(t.2 4,t.2 0)⟩
    exact Function.LeftInverse.injective (show Function.LeftInverse ψ φ from fun _ => rfl)
  have tot : Q.card = ∑ t ∈ I, (R t).card * (F t).card := by simp [Q,card_sigma]
  rw [←tot]
  refine card_le_card_of_injOn φ ?_ inj.injOn
  intro q h
  change q ∈ Q at h
  simp only [Q,mem_sigma,I,S,R,F,U,W,mem_product,mem_filter,mem_univ,true_and] at h
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i j hj
  simp only [mem_insert,mem_singleton] at hj
  repeat' cases_type And
  rcases hj with e|e|e <;> rw [e] <;> fin_cases i <;> assumption

lemma mass (B : Finset K) :
  let S := (univ : Finset (K × K)).filter fun e => e.1 + e.2 ∈ B
  let I := S ×ˢ S
  let U := fun t : (K × K) × (K × K) =>
    univ.filter fun x : K => x+t.1.2 ∈ B ∧ x+t.2.2 ∈ B
  let W := fun t : (K × K) × (K × K) =>
    univ.filter fun y : K => t.1.1+y ∈ B ∧ t.2.1+y ∈ B
  let R := fun t => ((U t ×ˢ W t).filter fun z => z.1+z.2 ∈ B)
  let N := Fintype.card K
  let E := (∑ z : K, (((B ×ˢ B).filter (fun t => t.1 - t.2 = z)).card)^2)
  (∑ t ∈ I, ((U t).card + (W t).card)) = 2*(N * B.card^4) ∧
    N*E^2 ≤ B.card * ∑ t ∈ I, (R t).card := by
  intro S I U W R N E
  obtain ⟨size,l,r⟩ := sizes B
  change ∀ x : K, (S.filter fun e => x+e.2 ∈ B).card = B.card^2 at l
  change ∀ y : K, (S.filter fun e => e.1+y ∈ B).card = B.card^2 at r
  constructor
  · have su : (∑ t ∈ I, (U t).card) = N*B.card^4 := by
      change (∑ t ∈ S ×ˢ S, (univ.filter fun x => x+t.1.2 ∈ B ∧ x+t.2.2 ∈ B).card) = _
      rw [pairs S univ (fun e x => x+e.2 ∈ B)]
      simp only [l,sum_const,card_univ,nsmul_eq_mul,N,Nat.cast_id]
      ring
    have sw : (∑ t ∈ I, (W t).card) = N*B.card^4 := by
      change (∑ t ∈ S ×ˢ S, (univ.filter fun y => t.1.1+y ∈ B ∧ t.2.1+y ∈ B).card) = _
      rw [pairs S univ (fun e y => e.1+y ∈ B)]
      simp only [r,sum_const,card_univ,nsmul_eq_mul,N,Nat.cast_id]
      ring
    rw [sum_add_distrib,su,sw,two_mul]
  · let P := fun e f : K × K => e.1+f.2 ∈ B ∧ f.1+e.2 ∈ B
    have H : (∑ t ∈ I, (R t).card) =
        ∑ e ∈ S, (S.filter fun f => P f e).card ^ 2 := by
      rw [←pairs S S P]
      apply sum_congr rfl
      intro t _
      apply congrArg Finset.card
      ext z
      simp only [R,S,U,W,P,mem_product,mem_filter,mem_univ,true_and]
      tauto
    rw [H]
    have h := cs S (fun e => (S.filter fun f => P f e).card)
    have ee : (∑ e ∈ S, (S.filter fun f => P f e).card) = N*E := edges_energy B
    change S.card = N*B.card at size
    rw [ee,size] at h
    have pos : 0 < N := Fintype.card_pos
    apply Nat.le_of_mul_le_mul_left _ pos
    rwa [←mul_assoc,←mul_assoc,←sq,←mul_pow]

/-- A uniform energy estimate from a common rectangle and one additional common edge. -/
theorem ten (B : Finset K) :
    let N := Fintype.card K
    let E := (∑ z : K, (((B ×ˢ B).filter (fun t => t.1 - t.2 = z)).card)^2)
    let V := (univ.filter (fun t : (Fin 5 → K) × (Fin 5 → K) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i+1, i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ B))
    N*E^10 ≤ B.card^21 * V.card := by
  intro N E V
  let S := (univ : Finset (K × K)).filter fun e => e.1 + e.2 ∈ B
  let I := S ×ˢ S
  let U := fun t : (K × K) × (K × K) =>
    univ.filter fun x : K => x+t.1.2 ∈ B ∧ x+t.2.2 ∈ B
  let W := fun t : (K × K) × (K × K) =>
    univ.filter fun y : K => t.1.1+y ∈ B ∧ t.2.1+y ∈ B
  let R := fun t => ((U t ×ˢ W t).filter fun z => z.1+z.2 ∈ B)
  let F := fun t => (((U t ×ˢ U t) ×ˢ (W t ×ˢ W t)).filter fun z =>
    z.1.1+z.2.1 ∈ B ∧ z.1.2+z.2.1 ∈ B ∧ z.1.1+z.2.2 ∈ B ∧ z.1.2+z.2.2 ∈ B)
  let M := ∑ t ∈ I, (R t).card
  have agg := aggregate I (fun t => (R t).card) (fun t => (U t).card)
    (fun t => (W t).card) (fun t => (F t).card) (fun t _ => box4 B (U t) (W t))
  have sides : (∑ t ∈ I, ((U t).card + (W t).card)) = 2*(N * B.card^4) := (mass B).1
  have lower : N*E^2 ≤ B.card*M := (mass B).2
  have incl : (∑ t ∈ I, (R t).card*(F t).card) ≤ V.card := embedded B
  rw [sides] at agg
  have hi : (2*M)^5 ≤ (2*(N * B.card^4))^4 * (2*V.card) :=
    agg.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ incl))
  have pos : 0 < N := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left (c:=32*N^4) _ (by positivity)
  calc
    _ = 32*(N*E^2)^5 := by ring
    _ ≤ 32*(B.card*M)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower 5)
    _ = B.card^5 * (2*M)^5 := by ring
    _ ≤ B.card^5 * ((2*(N * B.card^4))^4 * (2*V.card)) := Nat.mul_le_mul_left _ hi
    _ = _ := by ring

lemma upper_band (B : Finset K) :
    let N := Fintype.card K
    let E := (∑ z : K, (((B ×ˢ B).filter (fun t => t.1 - t.2 = z)).card)^2)
    let V := (univ.filter (fun t : (Fin 5 → K) × (Fin 5 → K) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i+1, i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ B))
    B.card^36 ≤ N^6*E^10 → B.card^15 ≤ N^5 * V.card := by
  intro N E V hi
  by_cases z : B.card=0
  · simp [z]
  apply Nat.le_of_mul_le_mul_left (c:=B.card^21) _ (by positivity)
  calc
    _ = B.card^36 := by ring
    _ ≤ N^6*E^10 := hi
    _ = N^5*(N*E^10) := by ring
    _ ≤ N^5*(B.card^21*V.card) := Nat.mul_le_mul_left _ (ten B)
    _ = _ := by ring

end GreenRungs

theorem OMA.solution : OMA.R_Green12_green_12_R1_H2_R1.H1 := by
  refine ⟨1,?_⟩
  intro K _ _ _ B N E V sparse _ _ _ mid
  rw [one_mul]
  apply GreenRungs.upper_band B
  have le : B.card ≤ N := by omega
  calc
    B.card^36 = B.card * (B.card^7)^5 := by ring
    _ ≤ N * (N*E^2)^5 := Nat.mul_le_mul le (Nat.pow_le_pow_left mid 5)
    _ = N^6 * E^10 := by ring
