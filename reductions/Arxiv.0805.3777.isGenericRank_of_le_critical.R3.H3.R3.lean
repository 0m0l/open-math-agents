import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3

/- Three finite families and a compressed interpolation problem for Friedland,
arXiv 0805.3777, Conjecture 5.1. The finite tests use ordinary and coupled
tangent induction. The split is exhaustive for the strict residue records
through second dimension 30. The other endpoints retain only c*(a*b-r)
unknowns. Each sample has at most a+b-2 independent row and column tests.

The finite argument specializes the record census of Matt Dorman.
The matrix conversion reuses the integral tangent argument over the
complex field. The endpoint theorem comes from reduction R3, PR 18795. -/

namespace FriedlandRecordInterpolation

theorem onto_iff_transpose_kernel {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) : Function.Surjective M.mulVec ↔ ∀ u, M.transpose.mulVec u = 0 → u = 0 := by
  classical
  change Function.Surjective M.mulVecLin ↔ ∀ u, M.transpose.mulVecLin u = 0 → u = 0
  rw [← LinearMap.range_eq_top,Submodule.eq_top_iff_finrank_eq,← LinearMap.ker_eq_bot',
    ← Submodule.finrank_eq_zero]
  have h := M.transpose.mulVecLin.finrank_range_add_finrank_ker
  have hr : Module.finrank K (LinearMap.range M.transpose.mulVecLin) =
      Module.finrank K (LinearMap.range M.mulVecLin) := M.rank_transpose
  omega

/-- Fixed factors and unrestricted variations in a three-factor tangent space,
encoded as a single finite matrix over the same field. -/
theorem tangent_iff_matrix {K A B C P : Type*} [Field K] [Fintype A] [Fintype B] [Fintype C]
    [Fintype P] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (x : P → A → K) (y : P → B → K) (z : P → C → K)
    (M : Matrix ((A × B) × C) (P × (A ⊕ (B ⊕ C))) K)
    (entry : ∀ i j k t s, M ((i,j),k) (t,s) =
      s.elim (fun i' => if i'=i then y t j*z t k else 0)
        (Sum.elim (fun j' => if j'=j then x t i*z t k else 0)
          (fun k' => if k'=k then x t i*y t j else 0))) :
    (∀ T : A → B → C → K, ∃ u : P → A → K, ∃ v : P → B → K, ∃ w : P → C → K,
      ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) ↔
    Function.Surjective M.mulVec := by
  have action (q : P × (A ⊕ (B ⊕ C)) → K) (i : A) (j : B) (k : C) :
      M.mulVec q ((i,j),k) = ∑ t, (q (t,.inl i)*(y t j*z t k) +
        x t i*(q (t,.inr (.inl j))*z t k) + x t i*(y t j*q (t,.inr (.inr k)))) := by
    change (∑ s, M ((i,j),k) s*q s)=_
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [entry,ite_mul,Finset.sum_ite_eq']
    ring
  constructor
  · intro spanning T
    obtain ⟨u,v,w,hit⟩ := spanning (fun i j k => T ((i,j),k))
    let q : P × (A ⊕ (B ⊕ C)) → K := fun (t,s) => s.elim (u t) (Sum.elim (v t) (w t))
    refine ⟨q,?_⟩
    funext ⟨⟨i,j⟩,k⟩
    exact (action q i j k).trans (hit i j k).symm
  · intro onto T
    obtain ⟨q,hit⟩ := onto (fun row => T row.1.1 row.1.2 row.2)
    refine ⟨fun t i => q (t,.inl i),fun t j => q (t,.inr (.inl j)),fun t k => q (t,.inr (.inr k)),?_⟩
    intro i j k
    exact (congrFun hit ((i,j),k)).symm.trans (action q i j k)

/-- Coordinates on the common annihilator of the point matrices suffice.
Each sample tests only a linear combination of the c coordinate vectors.
The local tests P can be chosen separately for each point. -/
theorem span_of_blocks {a b c r d s : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (B : Fin a × Fin b → Fin d → ℂ) (P : Fin r → Fin s → Fin d → ℂ)
    (cover : ∀ M : Fin a × Fin b → ℂ,
      (∀ t, ∑ ij : Fin a × Fin b, x t ij.1*y t ij.2*M ij=0) →
      ∃ v : Fin d → ℂ, ∀ ij, M ij=∑ l, B ij l*v l)
    (localTest : ∀ t (w : Fin d → ℂ),
      let M (ij) := ∑ l, B ij l*w l
      (∀ i, ∑ j, y t j*M (i,j)=0) → (∀ j, ∑ i, x t i*M (i,j)=0) →
      ∀ u, ∑ l, P t u l*w l=0)
    (joint : ∀ U : Fin c → Fin d → ℂ,
      (∀ t u, ∑ l, P t u l*(∑ k, z t k*U k l)=0) → U=0) :
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k)) := by
  let G : Matrix ((Fin a × Fin b) × Fin c) (Fin r × (Fin a ⊕ Fin b ⊕ Fin c)) ℂ :=
    fun row col =>
      col.2.elim (fun i => if i=row.1.1 then y col.1 row.1.2*z col.1 row.2 else 0)
        (Sum.elim (fun j => if j=row.1.2 then x col.1 row.1.1*z col.1 row.2 else 0)
          (fun k => if k=row.2 then x col.1 row.1.1*y col.1 row.1.2 else 0))
  refine ⟨x,y,z,(tangent_iff_matrix x y z G (fun _ _ _ _ _ => rfl)).mpr ?_⟩
  apply (onto_iff_transpose_kernel G).mpr
  intro T kernel
  obtain ⟨outer,row,col⟩ :=
    (LastSliceDual.transpose_kernel_iff x y z G (fun _ _ _ _ _ => rfl) T).mp kernel
  choose U repr using fun k => cover (fun ij => T (ij,k)) (outer k)
  have mix (t : Fin r) (ij : Fin a × Fin b) :
      (∑ l, B ij l*(∑ k, z t k*U k l)) = ∑ k, z t k*T (ij,k) := by
    simp only [repr,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
  have vanish : U=0 := by
    apply joint
    intro t
    apply localTest t (fun l => ∑ k, z t k*U k l)
    · intro i
      simpa only [mix] using row t i
    · intro j
      simpa only [mix] using col t j
  funext ⟨ij,k⟩
  rw [repr,vanish]
  simp

/-- When the side is even, testing the largest allowable multiplicity
decides the entire pencil condition. Only the forward implication is needed. -/
theorem pencil_sound (i j w r : ℕ)
    (ok : (let k := w/2
           let m := min i (min j (min r (r/k)))
           decide (w=2*k) && decide (2 ≤ m) && decide (2*(i*j-r) ≤ m*(i+j-2))) = true) :
    ∃ k m : ℕ, w=2*k ∧ k*m ≤ r ∧ 2 ≤ m ∧ m ≤ i ∧ m ≤ j ∧ m ≤ r ∧ 2*(i*j-r) ≤ m*(i+j-2) := by
  let k := w/2
  let M := min i (min j (min r (r/k)))
  simp only [Bool.and_eq_true,decide_eq_true_iff] at ok
  obtain ⟨⟨even,lo⟩,cap⟩ := ok
  have hM : M ≤ i ∧ M ≤ j ∧ M ≤ r ∧ M ≤ r/k := by dsimp [M]; omega
  have prod := Nat.mul_div_le r k
  exact ⟨k,M,even,(Nat.mul_le_mul_left k hM.2.2.2).trans prod,lo,hM.1,hM.2.1,hM.2.2.1,cap⟩

/- Exhaust the bounded arithmetic branch before invoking any geometry.
The block equalities use kernel reduction of finite lists. -/
set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem records {a b r : ℕ} (ha : 4 ≤ a) (ab : a ≤ b) (pos : 0 < r)
    (lt : r < (a-1)*(b-1)) :
    let S := a+b-2
    let c := min ((a-1)*(b-1)) (r*S/(a*b-r))
    let h := (a-1)*(b-1)+1-r
    let q := r-c
    let D := a*b-r
    b ≤ c → a*b*c ⌈/⌉ (a+b+c-2)=r →
    let pencil (i j w : ℕ) := ∃ k m : ℕ, w=2*k ∧ k*m ≤ r ∧ 2 ≤ m ∧ m ≤ i ∧ m ≤ j ∧
      m ≤ r ∧ 2*(i*j-r) ≤ m*(i+j-2)
    ¬(pencil a b c ∨ pencil b c a ∨ pencil a c b) →
    (b ≤ 30 ∧ ¬(3 ≤ h ∧ h+2 ≤ S ∧ r ≤ q*(1+S/h)) ∧ q ≤ h/h.gcd D ∧
      (∀ d : ℕ, 0<d → d<q → q*D-h*r < d*D%h)) →
    (a,b,c,r) ∈ ([(5,10,11,23), (6,11,11,28), (7,20,21,64), (7,23,25,76), (7,26,29,88), (8,10,10,31),
      (8,13,15,46), (9,18,19,70), (9,18,21,74), (10,11,17,52), (10,17,17,69), (10,19,20,81),
      (10,21,23,93), (10,23,23,98), (10,27,32,129), (11,14,15,61), (11,18,22,89), (11,22,29,117),
      (12,26,26,131), (13,14,20,81), (13,16,19,86), (13,19,19,96), (13,24,27,136), (13,29,35,176),
      (13,30,32,171), (14,17,17,88), (14,17,21,100), (14,18,20,101), (14,23,29,146), (16,17,23,116),
      (16,23,24,145), (16,26,29,175), (16,29,34,205), (17,22,25,151), (17,28,36,217), (18,19,27,149),
      (18,19,33,166), (18,21,21,137), (18,21,22,141), (19,20,26,157), (19,24,26,177), (19,24,29,189),
      (19,26,29,199), (19,26,31,207), (19,27,29,204), (20,22,33,199), (20,26,30,211), (20,29,32,235),
      (21,26,29,214), (22,23,29,204), (22,23,31,212), (22,27,27,217), (22,30,44,309), (23,29,45,316),
      (23,30,35,281), (24,24,36,253), (24,30,31,269), (25,26,32,257), (26,27,49,344), (26,29,37,310),
      (26,29,41,329), (27,27,43,330), (27,30,31,292), (27,30,46,369), (28,29,35,316), (29,30,41,364)] : List (ℕ × ℕ × ℕ × ℕ)) ∨
    (a,b,c,r) ∈ ([(5,8,8,17), (5,12,14,29), (5,23,23,54), (6,7,9,19), (6,8,11,23), (6,21,22,59),
      (7,8,9,23), (7,17,17,52), (7,29,33,100), (8,16,20,61), (8,23,26,87), (8,29,31,109),
      (9,16,20,67), (9,30,30,121), (10,14,16,59), (10,25,29,117), (10,29,35,141), (11,13,15,58),
      (11,17,17,74), (12,23,25,119), (12,30,37,173), (13,24,26,133), (14,15,25,101), (14,23,24,131),
      (14,28,38,191), (14,29,35,187), (15,26,28,163), (16,22,34,171), (16,27,29,179), (16,28,29,183),
      (17,21,35,176), (17,24,35,193), (18,19,29,155), (18,20,26,151), (18,29,38,239), (19,20,29,167)] : List (ℕ × ℕ × ℕ × ℕ)) ∨
    (a,b,c,r) ∈ ([(19,23,37,210), (19,26,39,235), (19,30,42,269), (20,25,40,241), (20,26,38,241), (21,26,34,235),
      (21,28,35,251), (22,23,41,247), (22,26,37,255), (22,28,33,251), (23,26,26,213), (23,26,30,233),
      (25,25,41,288), (26,26,36,283), (26,29,36,305), (27,28,50,367), (29,30,35,331)] : List (ℕ × ℕ × ℕ × ℕ)) := by
  intro S c h q D bc eq pencil off good
  obtain ⟨hb,ordinary,g,res⟩ := good
  let side (i j n : ℕ) := min ((i-1)*(j-1)) (n*(i+j-2)/(i*j-n))
  let pencilTest (i j w n : ℕ) :=
    let k := w/2
    let m := min i (min j (min n (n/k)))
    decide (w=2*k) && decide (2 ≤ m) && decide (2*(i*j-n) ≤ m*(i+j-2))
  let residues (v H m s : ℕ) :=
    (List.range v).all fun d => decide (d=0) || decide (s<d*m%H)
  let test (u v n : ℕ) :=
    let w := side u v n
    let H := (u-1)*(v-1)+1-n
    let d := n-w
    let m := u*v-n
    decide (v ≤ w) && decide (d ≤ H) && decide (0<n) &&
      decide (d ≤ H/H.gcd m) && residues d H m (d*m-H*n) &&
      decide ((u*v*w+(u+v+w-2)-1)/(u+v+w-2)=n) &&
      decide (¬(3 ≤ H ∧ H+2 ≤ u+v-2 ∧ n ≤ d*(1+(u+v-2)/H))) &&
      !(pencilTest u v w n || pencilTest v w u n || pencilTest u w v n)
  let row (u v : ℕ) :=
    ((List.range ((u-1)*(v-1))).filter (test u v)).map fun n => (u,v,side u v n,n)
  let block (u : ℕ) := ((List.range 31).filter fun v => decide (u ≤ v)).flatMap (row u)
  let census := ((List.range 31).filter fun u => decide (4 ≤ u)).flatMap block
  have ok : test a b r = true := by
    have le : q ≤ h := g.trans (Nat.div_le_self _ _)
    have costs : residues q h D (q*D-h*r) = true := by
      simp only [residues,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_iff]
      intro d hd
      exact (Nat.eq_zero_or_pos d).imp_right fun hd' => res d hd' hd
    have clear : (!(pencilTest a b c r || pencilTest b c a r || pencilTest a c b r)) = true := by
      rw [Bool.not_eq_true',← Bool.not_eq_true]
      simp only [Bool.or_eq_true]
      rintro ((e | e) | e)
      · exact off (.inl (pencil_sound a b c r e))
      · exact off (.inr (.inl (pencil_sound b c a r e)))
      · exact off (.inr (.inr (pencil_sound a c b r e)))
    simp only [test,Bool.and_eq_true,decide_eq_true_iff]
    rw [Nat.ceilDiv_eq_add_pred_div] at eq
    exact ⟨⟨⟨⟨⟨⟨⟨bc,le⟩,pos⟩,g⟩,costs⟩,eq⟩,ordinary⟩,clear⟩
  have mem : (a,b,c,r) ∈ census := by
    simp only [census,block,row,List.mem_flatMap,List.mem_map,List.mem_filter,
      List.mem_range,decide_eq_true_iff,Prod.mk.injEq]
    exact ⟨a,⟨by omega,ha⟩,b,⟨by omega,ab⟩,r,⟨lt,ok⟩,rfl,rfl,rfl,rfl⟩
  have block4 : block 4 =
      [] := by decide +kernel
  have block5 : block 5 =
      [(5,8,8,17), (5,10,11,23), (5,12,14,29), (5,23,23,54)] := by decide +kernel
  have block6 : block 6 =
      [(6,7,9,19), (6,8,11,23), (6,11,11,28), (6,21,22,59)] := by decide +kernel
  have block7 : block 7 =
      [(7,8,9,23), (7,17,17,52), (7,20,21,64), (7,23,25,76), (7,26,29,88), (7,29,33,100)] := by decide +kernel
  have block8 : block 8 =
      [(8,10,10,31), (8,13,15,46), (8,16,20,61), (8,23,26,87), (8,29,31,109)] := by decide +kernel
  have block9 : block 9 =
      [(9,16,20,67), (9,18,19,70), (9,18,21,74), (9,30,30,121)] := by decide +kernel
  have block10 : block 10 =
      [(10,11,17,52), (10,14,16,59), (10,17,17,69), (10,19,20,81), (10,21,23,93), (10,23,23,98),
      (10,25,29,117), (10,27,32,129), (10,29,35,141)] := by decide +kernel
  have block11 : block 11 =
      [(11,13,15,58), (11,14,15,61), (11,17,17,74), (11,18,22,89), (11,22,29,117)] := by decide +kernel
  have block12 : block 12 =
      [(12,23,25,119), (12,26,26,131), (12,30,37,173)] := by decide +kernel
  have block13 : block 13 =
      [(13,14,20,81), (13,16,19,86), (13,19,19,96), (13,24,26,133), (13,24,27,136), (13,29,35,176),
      (13,30,32,171)] := by decide +kernel
  have block14 : block 14 =
      [(14,15,25,101), (14,17,17,88), (14,17,21,100), (14,18,20,101), (14,23,24,131), (14,23,29,146),
      (14,28,38,191), (14,29,35,187)] := by decide +kernel
  have block15 : block 15 =
      [(15,26,28,163)] := by decide +kernel
  have block16 : block 16 =
      [(16,17,23,116), (16,22,34,171), (16,23,24,145), (16,26,29,175), (16,27,29,179), (16,28,29,183),
      (16,29,34,205)] := by decide +kernel
  have block17 : block 17 =
      [(17,21,35,176), (17,22,25,151), (17,24,35,193), (17,28,36,217)] := by decide +kernel
  have block18 : block 18 =
      [(18,19,27,149), (18,19,29,155), (18,19,33,166), (18,20,26,151), (18,21,21,137), (18,21,22,141),
      (18,29,38,239)] := by decide +kernel
  have block19 : block 19 =
      [(19,20,26,157), (19,20,29,167), (19,23,37,210), (19,24,26,177), (19,24,29,189), (19,26,29,199),
      (19,26,31,207), (19,26,39,235), (19,27,29,204), (19,30,42,269)] := by decide +kernel
  have block20 : block 20 =
      [(20,22,33,199), (20,25,40,241), (20,26,30,211), (20,26,38,241), (20,29,32,235)] := by decide +kernel
  have block21 : block 21 =
      [(21,26,29,214), (21,26,34,235), (21,28,35,251)] := by decide +kernel
  have block22 : block 22 =
      [(22,23,29,204), (22,23,31,212), (22,23,41,247), (22,26,37,255), (22,27,27,217), (22,28,33,251),
      (22,30,44,309)] := by decide +kernel
  have block23 : block 23 =
      [(23,26,26,213), (23,26,30,233), (23,29,45,316), (23,30,35,281)] := by decide +kernel
  have block24 : block 24 =
      [(24,24,36,253), (24,30,31,269)] := by decide +kernel
  have block25 : block 25 =
      [(25,25,41,288), (25,26,32,257)] := by decide +kernel
  have block26 : block 26 =
      [(26,26,36,283), (26,27,49,344), (26,29,36,305), (26,29,37,310), (26,29,41,329)] := by decide +kernel
  have block27 : block 27 =
      [(27,27,43,330), (27,28,50,367), (27,30,31,292), (27,30,46,369)] := by decide +kernel
  have block28 : block 28 =
      [(28,29,35,316)] := by decide +kernel
  have block29 : block 29 =
      [(29,30,35,331), (29,30,41,364)] := by decide +kernel
  have block30 : block 30 =
      [] := by decide +kernel
  let table : List (ℕ × ℕ × ℕ × ℕ) := [(5,8,8,17), (5,10,11,23), (5,12,14,29), (5,23,23,54), (6,7,9,19), (6,8,11,23),
      (6,11,11,28), (6,21,22,59), (7,8,9,23), (7,17,17,52), (7,20,21,64), (7,23,25,76),
      (7,26,29,88), (7,29,33,100), (8,10,10,31), (8,13,15,46), (8,16,20,61), (8,23,26,87),
      (8,29,31,109), (9,16,20,67), (9,18,19,70), (9,18,21,74), (9,30,30,121), (10,11,17,52),
      (10,14,16,59), (10,17,17,69), (10,19,20,81), (10,21,23,93), (10,23,23,98), (10,25,29,117),
      (10,27,32,129), (10,29,35,141), (11,13,15,58), (11,14,15,61), (11,17,17,74), (11,18,22,89),
      (11,22,29,117), (12,23,25,119), (12,26,26,131), (12,30,37,173), (13,14,20,81), (13,16,19,86),
      (13,19,19,96), (13,24,26,133), (13,24,27,136), (13,29,35,176), (13,30,32,171), (14,15,25,101),
      (14,17,17,88), (14,17,21,100), (14,18,20,101), (14,23,24,131), (14,23,29,146), (14,28,38,191),
      (14,29,35,187), (15,26,28,163), (16,17,23,116), (16,22,34,171), (16,23,24,145), (16,26,29,175),
      (16,27,29,179), (16,28,29,183), (16,29,34,205), (17,21,35,176), (17,22,25,151), (17,24,35,193),
      (17,28,36,217), (18,19,27,149), (18,19,29,155), (18,19,33,166), (18,20,26,151), (18,21,21,137),
      (18,21,22,141), (18,29,38,239), (19,20,26,157), (19,20,29,167), (19,23,37,210), (19,24,26,177),
      (19,24,29,189), (19,26,29,199), (19,26,31,207), (19,26,39,235), (19,27,29,204), (19,30,42,269),
      (20,22,33,199), (20,25,40,241), (20,26,30,211), (20,26,38,241), (20,29,32,235), (21,26,29,214),
      (21,26,34,235), (21,28,35,251), (22,23,29,204), (22,23,31,212), (22,23,41,247), (22,26,37,255),
      (22,27,27,217), (22,28,33,251), (22,30,44,309), (23,26,26,213), (23,26,30,233), (23,29,45,316),
      (23,30,35,281), (24,24,36,253), (24,30,31,269), (25,25,41,288), (25,26,32,257), (26,26,36,283),
      (26,27,49,344), (26,29,36,305), (26,29,37,310), (26,29,41,329), (27,27,43,330), (27,28,50,367),
      (27,30,31,292), (27,30,46,369), (28,29,35,316), (29,30,35,331), (29,30,41,364)]
  have enumeration : census = table := by
    have base : (List.range 31).filter (fun a => decide (4 ≤ a)) = [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] := by decide +kernel
    unfold census
    rw [base]
    simp only [List.flatMap_cons,List.flatMap_nil,
      block4,block5,block6,block7,block8,block9,
      block10,block11,block12,block13,block14,block15,
      block16,block17,block18,block19,block20,block21,
      block22,block23,block24,block25,block26,block27,
      block28,block29,block30]
    rfl
  rw [enumeration] at mem
  have belongs : ∀ p ∈ table, p ∈ ([(5,10,11,23), (6,11,11,28), (7,20,21,64), (7,23,25,76), (7,26,29,88), (8,10,10,31),
      (8,13,15,46), (9,18,19,70), (9,18,21,74), (10,11,17,52), (10,17,17,69), (10,19,20,81),
      (10,21,23,93), (10,23,23,98), (10,27,32,129), (11,14,15,61), (11,18,22,89), (11,22,29,117),
      (12,26,26,131), (13,14,20,81), (13,16,19,86), (13,19,19,96), (13,24,27,136), (13,29,35,176),
      (13,30,32,171), (14,17,17,88), (14,17,21,100), (14,18,20,101), (14,23,29,146), (16,17,23,116),
      (16,23,24,145), (16,26,29,175), (16,29,34,205), (17,22,25,151), (17,28,36,217), (18,19,27,149),
      (18,19,33,166), (18,21,21,137), (18,21,22,141), (19,20,26,157), (19,24,26,177), (19,24,29,189),
      (19,26,29,199), (19,26,31,207), (19,27,29,204), (20,22,33,199), (20,26,30,211), (20,29,32,235),
      (21,26,29,214), (22,23,29,204), (22,23,31,212), (22,27,27,217), (22,30,44,309), (23,29,45,316),
      (23,30,35,281), (24,24,36,253), (24,30,31,269), (25,26,32,257), (26,27,49,344), (26,29,37,310),
      (26,29,41,329), (27,27,43,330), (27,30,31,292), (27,30,46,369), (28,29,35,316), (29,30,41,364)] : List (ℕ × ℕ × ℕ × ℕ)) ∨
      p ∈ ([(5,8,8,17), (5,12,14,29), (5,23,23,54), (6,7,9,19), (6,8,11,23), (6,21,22,59),
      (7,8,9,23), (7,17,17,52), (7,29,33,100), (8,16,20,61), (8,23,26,87), (8,29,31,109),
      (9,16,20,67), (9,30,30,121), (10,14,16,59), (10,25,29,117), (10,29,35,141), (11,13,15,58),
      (11,17,17,74), (12,23,25,119), (12,30,37,173), (13,24,26,133), (14,15,25,101), (14,23,24,131),
      (14,28,38,191), (14,29,35,187), (15,26,28,163), (16,22,34,171), (16,27,29,179), (16,28,29,183),
      (17,21,35,176), (17,24,35,193), (18,19,29,155), (18,20,26,151), (18,29,38,239), (19,20,29,167)] : List (ℕ × ℕ × ℕ × ℕ)) ∨
      p ∈ ([(19,23,37,210), (19,26,39,235), (19,30,42,269), (20,25,40,241), (20,26,38,241), (21,26,34,235),
      (21,28,35,251), (22,23,41,247), (22,26,37,255), (22,28,33,251), (23,26,26,213), (23,26,30,233),
      (25,25,41,288), (26,26,36,283), (26,29,36,305), (27,28,50,367), (29,30,35,331)] : List (ℕ × ℕ × ℕ × ℕ)) := by decide +kernel
  exact belongs _ mem

end FriedlandRecordInterpolation

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R3

/-- Ordinary augmented splits, including a small explicit leaf. -/
def H1 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ ([(5,10,11,23), (6,11,11,28), (7,20,21,64), (7,23,25,76), (7,26,29,88), (8,10,10,31),
      (8,13,15,46), (9,18,19,70), (9,18,21,74), (10,11,17,52), (10,17,17,69), (10,19,20,81),
      (10,21,23,93), (10,23,23,98), (10,27,32,129), (11,14,15,61), (11,18,22,89), (11,22,29,117),
      (12,26,26,131), (13,14,20,81), (13,16,19,86), (13,19,19,96), (13,24,27,136), (13,29,35,176),
      (13,30,32,171), (14,17,17,88), (14,17,21,100), (14,18,20,101), (14,23,29,146), (16,17,23,116),
      (16,23,24,145), (16,26,29,175), (16,29,34,205), (17,22,25,151), (17,28,36,217), (18,19,27,149),
      (18,19,33,166), (18,21,21,137), (18,21,22,141), (19,20,26,157), (19,24,26,177), (19,24,29,189),
      (19,26,29,199), (19,26,31,207), (19,27,29,204), (20,22,33,199), (20,26,30,211), (20,29,32,235),
      (21,26,29,214), (22,23,29,204), (22,23,31,212), (22,27,27,217), (22,30,44,309), (23,29,45,316),
      (23,30,35,281), (24,24,36,253), (24,30,31,269), (25,26,32,257), (26,27,49,344), (26,29,37,310),
      (26,29,41,329), (27,27,43,330), (27,30,31,292), (27,30,46,369), (28,29,35,316), (29,30,41,364)] : List (ℕ × ℕ × ℕ × ℕ)) →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/-- Coupled splits for the first group of exceptional records. -/
def H2 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ ([(5,8,8,17), (5,12,14,29), (5,23,23,54), (6,7,9,19), (6,8,11,23), (6,21,22,59),
      (7,8,9,23), (7,17,17,52), (7,29,33,100), (8,16,20,61), (8,23,26,87), (8,29,31,109),
      (9,16,20,67), (9,30,30,121), (10,14,16,59), (10,25,29,117), (10,29,35,141), (11,13,15,58),
      (11,17,17,74), (12,23,25,119), (12,30,37,173), (13,24,26,133), (14,15,25,101), (14,23,24,131),
      (14,28,38,191), (14,29,35,187), (15,26,28,163), (16,22,34,171), (16,27,29,179), (16,28,29,183),
      (17,21,35,176), (17,24,35,193), (18,19,29,155), (18,20,26,151), (18,29,38,239), (19,20,29,167)] : List (ℕ × ℕ × ℕ × ℕ)) →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/-- Coupled splits for the larger exceptional records. -/
def H3 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ ([(19,23,37,210), (19,26,39,235), (19,30,42,269), (20,25,40,241), (20,26,38,241), (21,26,34,235),
      (21,28,35,251), (22,23,41,247), (22,26,37,255), (22,28,33,251), (23,26,26,213), (23,26,30,233),
      (25,25,41,288), (26,26,36,283), (26,29,36,305), (27,28,50,367), (29,30,35,331)] : List (ℕ × ℕ × ℕ × ℕ)) →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/-- Outside the finite table use a common coordinate space of dimension D
for all c slices and local maps with just S scalar tests per point. -/
def H4 : Prop :=
  ∀ a b r : ℕ, 4 ≤ a → a ≤ b → 0 < r → r < (a-1)*(b-1) →
    let S := a+b-2
    let c := min ((a-1)*(b-1)) (r*S/(a*b-r))
    let h := (a-1)*(b-1)+1-r
    let q := r-c
    let D := a*b-r
    b ≤ c → a*b*c ⌈/⌉ (a+b+c-2)=r →
    let pencil (i j w : ℕ) := ∃ k m : ℕ, w=2*k ∧ k*m ≤ r ∧ 2 ≤ m ∧ m ≤ i ∧ m ≤ j ∧
      m ≤ r ∧ 2*(i*j-r) ≤ m*(i+j-2)
    ¬(pencil a b c ∨ pencil b c a ∨ pencil a c b) →
    ¬(b ≤ 30 ∧ ¬(3 ≤ h ∧ h+2 ≤ S ∧ r ≤ q*(1+S/h)) ∧ q ≤ h/h.gcd D ∧
      (∀ d : ℕ, 0<d → d<q → q*D-h*r < d*D%h)) →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∃ B : Fin a × Fin b → Fin D → ℂ, ∃ P : Fin r → Fin S → Fin D → ℂ,
    (∀ M : Fin a × Fin b → ℂ,
      (∀ t, ∑ ij : Fin a × Fin b, x t ij.1*y t ij.2*M ij=0) →
      ∃ v : Fin D → ℂ, ∀ ij, M ij=∑ l, B ij l*v l) ∧
    (∀ t (w : Fin D → ℂ),
      let M (ij) := ∑ l, B ij l*w l
      (∀ i, ∑ j, y t j*M (i,j)=0) → (∀ j, ∑ i, x t i*M (i,j)=0) →
      ∀ u, ∑ l, P t u l*w l=0) ∧
    ∀ U : Fin c → Fin D → ℂ,
      (∀ t u, ∑ l, P t u l*(∑ k, z t k*U k l)=0) → U=0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3.H3 := by
  intro first second third remaining a b r ha ab pos lt c bc count pencil off
  refine CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by omega) ab bc count.symm ?_
  let S := a+b-2
  let h := (a-1)*(b-1)+1-r
  let q := r-c
  let D := a*b-r
  by_cases record : b ≤ 30 ∧ ¬(3 ≤ h ∧ h+2 ≤ S ∧ r ≤ q*(1+S/h)) ∧ q ≤ h/h.gcd D ∧
      (∀ d : ℕ, 0<d → d<q → q*D-h*r < d*D%h)
  · rcases FriedlandRecordInterpolation.records ha ab pos lt bc count off record with m|m|m
    · exact first a b c r m
    · exact second a b c r m
    · exact third a b c r m
  obtain ⟨x,y,z,B,P,cover,localTest,joint⟩ := remaining a b r ha ab pos lt bc count off record
  exact FriedlandRecordInterpolation.span_of_blocks x y z B P cover localTest joint

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R3
