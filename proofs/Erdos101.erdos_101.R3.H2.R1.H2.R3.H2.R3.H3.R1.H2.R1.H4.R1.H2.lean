import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1_H4_R1
/-! # Density budget for rainbow four-point secants
The two complementary colors bound every degree. Summing common neighbors and using the strict off-diagonal count gives the stated algebraic obstruction. -/
-- Credit: @Aranduil
noncomputable section
namespace Erdos101Neighbors
open Finset
open scoped Classical

private lemma product_budget_aux (b c d : ℝ) (hb : 0≤b) (bc : b≤c) (bd : b≤d) :
    27*b*c*d ≤ (b+c+d)^3 := by
  let x := c-b
  let y := d-b
  have xn : 0≤x := sub_nonneg.mpr bc
  have yn : 0≤y := sub_nonneg.mpr bd
  have sq : 0≤x^2-x*y+y^2 := by nlinarith only [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
  have first := mul_nonneg hb sq
  have last : 0≤(x+y)^3 := by positivity
  dsimp [x,y] at first last
  nlinarith only [first,last]

theorem product_budget (b c d : ℝ) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    27*b*c*d ≤ (b+c+d)^3 := by
  rcases le_total b c with bc|cb
  · rcases le_total b d with bd|db
    · exact product_budget_aux b c d hb bc bd
    · linarith only [product_budget_aux d b c hd db (db.trans bc)]
  · rcases le_total c d with cd|dc
    · linarith only [product_budget_aux c b d hc cb cd]
    · linarith only [product_budget_aux d b c hd (dc.trans cb) dc]

theorem pair_weight {α : Type*} [DecidableEq α] (A Y : Finset α) (E : Finset (α×α)) :
    ∑ z ∈ A×ˢ A, (Y.filter (fun y => (z.1,y)∈E ∧ (z.2,y)∈E)).card =
    ∑ y ∈ Y, (A.filter (fun x => (x,y)∈E)).card^2 := by
  calc _ = ∑ z ∈ A×ˢ A, ∑ y ∈ Y, (if (z.1,y)∈E ∧ (z.2,y)∈E then 1 else 0 : ℕ) := by simp
       _ = ∑ y ∈ Y, ∑ z ∈ A×ˢ A, (if (z.1,y)∈E ∧ (z.2,y)∈E then 1 else 0 : ℕ) := Finset.sum_comm
       _ = _ := by
         apply Finset.sum_congr rfl
         intro y hy
         let N := A.filter (fun x => (x,y)∈E)
         have eq : (A×ˢ A).filter (fun z => (z.1,y)∈E ∧ (z.2,y)∈E)=N×ˢ N := by
           ext z; simp only [N,Finset.mem_filter,Finset.mem_product];tauto
         simp only [Finset.sum_boole,eq,Finset.card_product,pow_two]
         rfl

theorem heavy_bound {α : Type*} [DecidableEq α] (A Y : Finset α) (E : Finset (α×α))
    (c d : ℕ) (h : ℝ) (cap : ∀ y∈Y,(A.filter (fun x => (x,y)∈E)).card≤c ∧ (A.filter (fun x => (x,y)∈E)).card≤d) :
    let H := (A×ˢ A).filter (fun z => z.1≠z.2 ∧ h≤((Y.filter (fun y => (z.1,y)∈E ∧ (z.2,y)∈E)).card:ℝ))
    (H.card:ℝ)*h ≤ (Y.card:ℝ)*c*d := by
  intro H
  let w := fun z : α×α => (Y.filter (fun y => (z.1,y)∈E ∧ (z.2,y)∈E)).card
  have hge (z : α×α) (hz : z∈H) : h≤(w z:ℝ) := (Finset.mem_filter.mp hz).2.2
  have sub : H⊆A×ˢ A := Finset.filter_subset _ _
  have count : ∑ z ∈ H,w z ≤ Y.card*c*d := calc
    _ ≤ ∑ z ∈ A×ˢ A,w z := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = _ := pair_weight A Y E
    _ ≤ ∑ _y ∈ Y,c*d := Finset.sum_le_sum (fun y hy => by rw [pow_two];exact Nat.mul_le_mul (cap y hy).1 (cap y hy).2)
    _ = _ := by simp [Nat.mul_assoc]
  calc _ = ∑ _z ∈ H,h := by simp
       _ ≤ ∑ z ∈ H,(w z:ℝ) := Finset.sum_le_sum hge
       _ ≤ _ := by exact_mod_cast count

/-- Failure forces the density below the real root of the cubic budget for four colors. -/
theorem obstruction (n a b c d F : ℕ) (k : ℝ) (kp : 0<k) (np : 0<n)
    (parts : a+b+c+d≤n) (pairs : F<a^2) (mass : (F:ℝ)*(k*(n:ℝ))≤(b:ℝ)*c*d)
    (lower : k*(n:ℝ)^2≤F) : 27*k^2 < (1-Real.sqrt k)^3 := by
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have bound : (F:ℝ)<(a:ℝ)^2 := by exact_mod_cast pairs
  have sq : (Real.sqrt k*(n:ℝ))^2 < (a:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt kp.le]
    exact lower.trans_lt bound
  have root : Real.sqrt k*(n:ℝ)<a := by
    by_contra! h
    exact (not_le_of_gt sq) (pow_le_pow_left₀ (by positivity) h 2)
  have hparts : (a:ℝ)+b+c+d≤n := by exact_mod_cast parts
  have room : (b:ℝ)+c+d < (1-Real.sqrt k)*n := by nlinarith only [root,hparts]
  have cube := pow_lt_pow_left₀ room (show 0≤(b:ℝ)+c+d by positivity) (show 3≠0 by decide)
  have prod := product_budget (b:ℝ) c d (by positivity) (by positivity) (by positivity)
  have weight := mul_le_mul_of_nonneg_right lower (show 0≤k*(n:ℝ) by positivity)
  have merged : (27*k^2)*(n:ℝ)^3 < (1-Real.sqrt k)^3*(n:ℝ)^3 := by
    nlinarith only [prod,cube,weight,mass]
  exact (mul_lt_mul_iff_left₀ (show 0<(n:ℝ)^3 by positivity)).mp merged

/-- A rational sufficient cutoff, slightly below 1/9. -/
theorem rational_cutoff (k : ℝ) (hk : 8/75≤k) : (1-Real.sqrt k)^3≤27*k^2 := by
  have root : (16/49:ℝ)≤Real.sqrt k := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)
  have cube : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (n:=3) (by decide)
  have bound := cube.monotone (show 1-Real.sqrt k≤1-16/49 by linarith)
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8/75) hk 2
  nlinarith only [bound,sq]


end Erdos101Neighbors

open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

private theorem secant_degree (V A Y Z : Finset ℝ²) (E : Finset (ℝ²×ℝ²))
    (y : ℝ²) (ym : y∈Y) (dis : Disjoint Y Z)
    (info : ∀ x∈A,(x,y)∈E →
      let L := line[ℝ,x,y]
      L∈linesWithPointsFor 4 (V:Set ℝ²) ∧ (A.filter (fun p=>p∈L)).card=1 ∧
        (Z.filter (fun p=>p∈L)).card=1) :
    (A.filter (fun x=>(x,y)∈E)).card≤Z.card := by
  classical
  let U := A.filter (fun x=>(x,y)∈E)
  have data (u : U) := info u (Finset.mem_filter.mp u.property).1 (Finset.mem_filter.mp u.property).2
  have chooseZ (u : U) : ∃ z:ℝ²,z∈Z ∧ z∈line[ℝ,(u:ℝ²),y] := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<(Z.filter (fun p=>p∈line[ℝ,(u:ℝ²),y])).card by rw [(data u).2.2];decide)
    exact ⟨z,Finset.mem_filter.mp hz⟩
  choose f hf using chooseZ
  let g (u : U) : Z := ⟨f u,(hf u).1⟩
  have inject : Function.Injective g := by
    intro u v eq
    have same : f u=f v := congrArg Subtype.val eq
    have ne : y≠f u := by
      intro e
      exact Finset.disjoint_left.mp dis ym (e ▸ (hf u).1)
    have first := OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3.line_eq_of_mem_linesWithPointsFor
      (data u).1 (right_mem_affineSpan_pair ℝ (u:ℝ²) y) (hf u).2 ne
    have second := OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3.line_eq_of_mem_linesWithPointsFor
      (data v).1 (right_mem_affineSpan_pair ℝ (v:ℝ²) y) (show f u∈line[ℝ,(v:ℝ²),y] by rw [same];exact (hf v).2) ne
    have ll := first.symm.trans second
    apply Subtype.ext
    apply Finset.card_le_one.mp (data v).2.1.le
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp u.property).1,ll ▸ left_mem_affineSpan_pair ℝ (u:ℝ²) y⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp v.property).1,left_mem_affineSpan_pair ℝ (v:ℝ²) y⟩
  simpa [U] using Fintype.card_le_of_injective g inject

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1_H4_R1.H2 := by
  classical
  intro κ kp kk V vn A Y C D sub dis E
  obtain ⟨av,yv,cv,dv⟩ := sub
  obtain ⟨ay,ac,ad,yc,yd,cd⟩ := dis
  have cap (y : ℝ²) (hy : y∈Y) : (A.filter (fun x=>(x,y)∈E)).card≤C.card ∧
        (A.filter (fun x=>(x,y)∈E)).card≤D.card := by
    constructor
    · apply secant_degree V A Y C E y hy yc
      intro x hx em
      obtain ⟨_,rich,a,_,c,_,_⟩ := Finset.mem_filter.mp em
      exact ⟨rich,a,c⟩
    · apply secant_degree V A Y D E y hy yd
      intro x hx em
      obtain ⟨_,rich,a,_,_,d,_⟩ := Finset.mem_filter.mp em
      exact ⟨rich,a,d⟩
  have parts := Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.union_subset av yv) cv) dv)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨ad,yd⟩,cd⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac,yc⟩),Finset.card_union_of_disjoint ay] at parts
  let H := (A×ˢ A).filter (fun z => z.1≠z.2 ∧ κ*(V.card:ℝ)≤((Y.filter (fun y => (z.1,y)∈E ∧ (z.2,y)∈E)).card:ℝ))
  have off : H⊆A.offDiag := by
    intro z hz
    obtain ⟨prod,ne,_⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_product.mp prod).1,(Finset.mem_product.mp prod).2,ne⟩
  have count := Finset.card_le_card off
  rw [Finset.offDiag_card] at count
  change (H.card:ℝ)<κ*(V.card:ℝ)^2
  by_contra! lower
  have npos : 0<(V.card:ℝ) := by exact_mod_cast vn
  have fh : 0<(H.card:ℝ) := lt_of_lt_of_le (by positivity) lower
  have ah : 0<A.card := by
    by_contra! az
    have := Nat.eq_zero_of_le_zero az
    rw [this] at count
    simp at count
    simp [count] at fh
  have sz : H.card<A.card^2 := by rw [pow_two];have := Nat.mul_pos ah ah;omega
  exact (not_lt_of_ge kk) (Erdos101Neighbors.obstruction _ _ _ _ _ H.card κ kp vn parts sz
    (Erdos101Neighbors.heavy_bound A Y E C.card D.card (κ*(V.card:ℝ)) cap) lower)
