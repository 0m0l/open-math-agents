import OMAStatements.S_oeis_a262827
/-!
Z.-W. Sun, OEIS A262827. Weighted dilation and two-channel
bitset convolution. All finite certificates reduce in the kernel.
-/
namespace OMA.R_oeis_a262827_R1
open OMA.S_oeis_a262827

def H1 : Prop := ∀ n : ℕ, 2500000 < n →
    (∀ p : ℕ, Nat.Prime p → ¬p^12 ∣ n) →
    let hit := fun (u : ℕ × ℕ × ℕ) =>
      let r := u.1^3 + u.2.1^4 + 2*u.2.2^4
      r ≤ n ∧ IsSquare (n-r)
    ∃ i j, i ≠ j ∧ hit i ∧ hit j

def H2 : Prop := ∀ (m p : ℕ), m ∈ ({0,14,15,21,22,23,62,71,78,87,136,216,405,437,448,477,535,583,591,623,671,696,885,950,1046,1135,1206,1208,1248,1317,2288,2383,2543,3167,3717,3974,6847,7918,8328,9096,21935} : Finset ℕ) →
    0 < m → Nat.Prime p → 100 < p →
    ∃ w x y z : ℕ, w^2+x^3+y^4+2*z^4=p^12*m ∧ (w%p^6≠0 ∨ x%p^4≠0 ∨ y%p^3≠0 ∨ z%p^3≠0)

lemma single (L : List ℕ) (n : ℕ)
    (h : (L.foldr (fun i r => r ||| ((1:ℕ) <<< i)) 0).testBit n) : n ∈ L := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact List.mem_cons_of_mem _ (ih h)
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    have t := h.2
    rw [show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at t
    exact List.mem_cons.mpr (Or.inl (by omega))

-- Two parallel channels count up to saturation at two. A cross term
-- is sound because the leading indices of different shifts are distinct.
lemma mix {α : Type} (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ)
    (R : ℕ → α → Prop) (W : ℕ → ℕ × α → Prop)
    (one : ∀ m, v.1.testBit m → ∃ b, R m b)
    (two : ∀ m, v.2.testBit m → ∃ b c, R m b ∧ R m c ∧ b ≠ c)
    (lift : ∀ i m b, R m b → W (f i + m) (i,b)) (hn : L.Nodup) (n : ℕ) :
    let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
      L.foldr (fun i (r : ℕ × ℕ) =>
        let t := v.1 <<< f i
        (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
    ((M f v L).1.testBit n → ∃ b, W n b ∧ b.1 ∈ L) ∧
    ((M f v L).2.testBit n → ∃ b c, W n b ∧ W n c ∧ b ≠ c) := by
  let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
      L.foldr (fun i (r : ℕ × ℕ) =>
        let t := v.1 <<< f i
        (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
  change ((M f v L).1.testBit n → _) ∧ ((M f v L).2.testBit n → _)
  induction L with
  | nil => simp [M]
  | cons i L ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp hn
    obtain ⟨left,right⟩ := ih nd
    let t := v.1 <<< f i
    let r := M f v L
    have hit (h : t.testBit n) : ∃ b, W n (i,b) := by
      simp only [t,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨b,g⟩ := one _ h.2
      exact ⟨b,by simpa only [show f i+(n-f i)=n by omega] using lift i _ b g⟩
    constructor
    · intro h
      change (r.1 ||| t).testBit n = true at h
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · obtain ⟨b,g,j⟩ := left h
        exact ⟨b,g,List.mem_cons_of_mem _ j⟩
      obtain ⟨b,g⟩ := hit h
      exact ⟨(i,b),g,by simp⟩
    · intro h
      change ((r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t)).testBit n = true at h
      simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at h
      rcases h with (h|h)|⟨a,b⟩
      · exact right h
      · simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨b,c,g,G,ne⟩ := two _ h.2
        have e : f i + (n-f i)=n := by omega
        exact ⟨(i,b),(i,c),by simpa only [e] using lift i _ b g,
          by simpa only [e] using lift i _ c G,fun h => ne (congrArg Prod.snd h)⟩
      · obtain ⟨z,g,j⟩ := left a
        obtain ⟨u,k⟩ := hit b
        exact ⟨z,(i,u),g,k,fun e => no (by simpa [e] using j)⟩

lemma getbit (b n m : ℕ) (h : n < m) (e : b % 2^m = 2^m-1) : b.testBit n := by
  have t := congrArg (fun k : ℕ => k.testBit n) e
  simpa [Nat.testBit_mod_two_pow,h] using t


lemma bound (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | t.1^2+t.2.1^3+t.2.2.1^4+2*t.2.2.2^4=n}.Finite := by
  have b := Set.finite_Iic n
  refine (b.prod (b.prod (b.prod b))).subset ?_
  rintro ⟨w,x,y,z⟩ h
  change w^2+x^3+y^4+2*z^4=n at h
  change w ≤ n ∧ x ≤ n ∧ y ≤ n ∧ z ≤ n
  have := Nat.le_self_pow (by decide : 2 ≠ 0) w
  have := Nat.le_self_pow (by decide : 3 ≠ 0) x
  have := Nat.le_self_pow (by decide : 4 ≠ 0) y
  have := Nat.le_self_pow (by decide : 4 ≠ 0) z
  omega

lemma dilate (p w x y z : ℕ) :
    (p^6*w)^2+(p^4*x)^3+(p^3*y)^4+2*(p^3*z)^4=p^12*(w^2+x^3+y^4+2*z^4) := by ring

theorem grow (n p : ℕ) (hp : 0 < p) : a n ≤ a (p^12*n) := by
  unfold a
  refine Set.ncard_le_ncard_of_injOn
    (fun (t : ℕ × ℕ × ℕ × ℕ) => (p^6*t.1,p^4*t.2.1,p^3*t.2.2.1,p^3*t.2.2.2))
    ?_ ?_ (bound _)
  · rintro ⟨w,x,y,z⟩ h
    change w^2+x^3+y^4+2*z^4=n at h
    change (p^6*w)^2+(p^4*x)^3+(p^3*y)^4+2*(p^3*z)^4=p^12*n
    rw [dilate,h]
  · intro u _ v _ h
    simpa [Prod.ext_iff,ne_of_gt hp] using h

lemma step {α : Type} (f : ℕ → ℕ) (v : ℕ × ℕ) (k : ℕ)
    (R : ℕ → α → Prop) (W : ℕ → ℕ × α → Prop)
    (hits : ∀ m, (v.1.testBit m → ∃ b, R m b) ∧
      (v.2.testBit m → ∃ b c, R m b ∧ R m c ∧ b ≠ c))
    (lift : ∀ i m b, R m b → W (f i + m) (i,b)) :
    let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
      L.foldr (fun i (r : ℕ × ℕ) =>
        let t := v.1 <<< f i
        (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
    let u := M f v (List.range k)
    ∀ n, (u.1.testBit n → ∃ b, W n b) ∧ (u.2.testBit n → ∃ b c, W n b ∧ W n c ∧ b ≠ c) := by
  intro M u n
  have h := mix f v (List.range k) R W (fun m => (hits m).1) (fun m => (hits m).2)
    lift List.nodup_range n
  exact ⟨fun p => let ⟨b,t,_⟩ := h.1 p; ⟨b,t⟩,h.2⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma finite_masks :
    let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
      L.foldr (fun i (r : ℕ × ℕ) =>
        let t := v.1 <<< f i
        (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
    let sh := fun (I : List ℕ) => I.foldr (fun i r => r ||| ((1:ℕ) <<< i)) 0
    let W := (List.range 1582).map (fun j => j^2)
    let z := M (fun j => 2*j^4) (sh W,0) (List.range 34)
    let y := M (fun j => j^4) z (List.range 40)
    let u := M (fun j => j^3) y (List.range 136)
    let ex := sh [0,14,15,21,22,23,62,71,78,87,136,216,405,437,448,477,535,583,591,623,671,696,885,950,1046,1135,1206,1208,1248,1317,2288,2383,2543,3167,3717,3974,6847,7918,8328,9096,21935]
    u.1 % 2^2500001 = 2^2500001-1 ∧ (u.2 ||| ex) % 2^2500001 = 2^2500001-1 := by
  decide +kernel

set_option maxRecDepth 5000 in
theorem finite_range (n : ℕ) (hn : n ≤ 2500000) :
    0 < a n ∧ (a n = 1 → n ∈ ({0,14,15,21,22,23,62,71,78,87,136,216,405,437,448,477,535,583,591,623,671,696,885,950,1046,1135,1206,1208,1248,1317,2288,2383,2543,3167,3717,3974,6847,7918,8328,9096,21935} : Finset ℕ)) := by
  let M := fun (f : ℕ → ℕ) (v : ℕ × ℕ) (L : List ℕ) =>
    L.foldr (fun i (r : ℕ × ℕ) =>
      let t := v.1 <<< f i
      (r.1 ||| t, (r.2 ||| (v.2 <<< f i)) ||| (r.1 &&& t))) (0,0)
  let sh := fun (I : List ℕ) => I.foldr (fun i r => r ||| ((1:ℕ) <<< i)) 0
  let W := (List.range 1582).map (fun j => j^2)
  let z := M (fun j => 2*j^4) (sh W,0) (List.range 34)
  let y := M (fun j => j^4) z (List.range 40)
  let u := M (fun j => j^3) y (List.range 136)
  let ex := sh [0,14,15,21,22,23,62,71,78,87,136,216,405,437,448,477,535,583,591,623,671,696,885,950,1046,1135,1206,1208,1248,1317,2288,2383,2543,3167,3717,3974,6847,7918,8328,9096,21935]
  let R := fun (j w : ℕ) => w^2=j
  let S := fun (j : ℕ) (b : ℕ × ℕ) => b.2^2+2*b.1^4=j
  let T := fun (j : ℕ) (b : ℕ × ℕ × ℕ) => b.2.2^2+b.1^4+2*b.2.1^4=j
  let Q := fun (j : ℕ) (b : ℕ × ℕ × ℕ × ℕ) => b.2.2.2^2+b.1^3+b.2.1^4+2*b.2.2.1^4=j
  have hS := step (fun i => 2*i^4) (sh W,0) 34 R S (by
    intro m
    constructor
    · intro h
      dsimp only [sh] at h
      obtain ⟨k,_,eq⟩ := List.mem_map.mp (single W m h)
      exact ⟨k,eq⟩
    · simp) (by intro i m b h;dsimp [S,R] at h ⊢; omega)
  have hT := step (fun i => i^4) z 40 S T hS (by intro i m b h; dsimp [T,S] at h ⊢; omega)
  have hQ := step (fun i => i^3) y 136 T Q hT (by intro i m b h; dsimp [Q,T] at h ⊢; omega)
  have masks : u.1 % 2^2500001 = 2^2500001-1 ∧ (u.2 ||| ex) % 2^2500001 = 2^2500001-1 := finite_masks
  have hit := getbit _ n _ (by omega) masks.1
  obtain ⟨⟨i,j,k,l⟩,ok⟩ := (hQ n).1 hit
  refine ⟨(Set.ncard_pos (bound n)).mpr ⟨(l,i,j,k),ok⟩,?_⟩
  intro eq
  have hh := getbit _ n _ (by omega) masks.2
  rw [Nat.testBit_or,Bool.or_eq_true] at hh
  rcases hh with h|h
  · obtain ⟨⟨i,j,k,l⟩,⟨I,J,K,L⟩,g,f,ne⟩ := (hQ n).2 h
    have b : 1 < a n := (Set.one_lt_ncard (bound n)).mpr
      ⟨(l,i,j,k),g,(L,I,J,K),f,by intro h; apply ne; simp only [Prod.mk.injEq] at h ⊢; tauto⟩
    omega
  · have t := single [0,14,15,21,22,23,62,71,78,87,136,216,405,437,448,477,535,583,591,623,671,696,885,950,1046,1135,1206,1208,1248,1317,2288,2383,2543,3167,3717,3974,6847,7918,8328,9096,21935] n h
    simpa using t

set_option maxRecDepth 4000 in
lemma audit :
    ∃ L : List (ℕ × ℕ × ℕ × ℕ), L.map Prod.fst = [0,14,15,21,22,23,62,71,78,87,136,216,405,437,448,477,535,583,591,623,671,696,885,950,1046,1135,1206,1208,1248,1317,2288,2383,2543,3167,3717,3974,6847,7918,8328,9096,21935] ∧
      ∀ t ∈ L, ∀ y : Fin 13, y.val^4 ≤ t.1 → ∀ z : Fin 11, 2*z.val^4 ≤ t.1 →
        ∀ x : Fin 28,
          let k := x.val^3+y.val^4+2*z.val^4
          k ≤ t.1 → (t.1-k).sqrt^2=t.1-k → (x.val,y.val,z.val)=t.2 := by
  refine ⟨[(0,0,0,0),(14,2,0,1),(15,2,1,1),(21,1,2,0),(22,0,2,1),(23,1,2,1),(62,2,2,1),(71,4,1,1),(78,3,0,1),(87,0,3,1),(136,5,0,1),(216,6,0,0),(405,0,3,0),(437,0,3,2),(448,0,2,2),(477,5,4,2),(535,7,2,2),(583,1,4,1),(591,3,2,4),(623,6,3,1),(671,2,5,1),(696,2,4,2),(885,4,5,0),(950,1,5,0),(1046,3,2,3),(1135,6,3,3),(1206,8,2,1),(1208,7,3,0),(1248,5,0,3),(1317,1,5,3),(2288,4,4,2),(2383,9,6,3),(2543,3,2,0),(3167,2,3,3),(3717,15,2,1),(3974,13,4,0),(6847,15,4,4),(7918,10,0,7),(8328,1,9,1),(9096,18,6,2),(21935,26,1,1)],rfl,?_⟩
  decide +kernel

lemma size {n : ℕ} (h : n ∈ ({0,14,15,21,22,23,62,71,78,87,136,216,405,437,448,477,535,583,591,623,671,696,885,950,1046,1135,1206,1208,1248,1317,2288,2383,2543,3167,3717,3974,6847,7918,8328,9096,21935} : Finset ℕ)) : n ≤ 21935 ∧ (n=0 ∨ 14≤n) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  omega

theorem listed_singletons (n : ℕ) (hn : n ∈ ({0,14,15,21,22,23,62,71,78,87,136,216,405,437,448,477,535,583,591,623,671,696,885,950,1046,1135,1206,1208,1248,1317,2288,2383,2543,3167,3717,3974,6847,7918,8328,9096,21935} : Finset ℕ)) : a n=1 := by
  have hi := (size hn).1
  have pos := (finite_range n (by omega)).1
  obtain ⟨L,e,h⟩ := audit
  have m : n ∈ L.map Prod.fst := by rw [e];simpa using hn
  obtain ⟨⟨i,t⟩,mem,im⟩ := List.mem_map.mp m
  change i=n at im
  subst i
  have same (w x y z : ℕ) (p : w^2+x^3+y^4+2*z^4=n) : (x,y,z)=t := by
    have hx : x < 28 := by
      by_contra g
      have := Nat.pow_le_pow_left (by omega : 28 ≤ x) 3
      omega
    have hy : y < 13 := by
      by_contra g
      have := Nat.pow_le_pow_left (by omega : 13 ≤ y) 4
      omega
    have hz : z < 11 := by
      by_contra g
      have := Nat.pow_le_pow_left (by omega : 11 ≤ z) 4
      omega
    have h' := h (n,t) mem ⟨y,hy⟩ (show y^4 ≤ n by omega)
      ⟨z,hz⟩ (show 2*z^4 ≤ n by omega) ⟨x,hx⟩
    dsimp only at h'
    apply h' (by omega)
    rw [show n-(x^3+y^4+2*z^4)=w^2 by omega,Nat.sqrt_eq']
  have up : a n ≤ 1 := by
    apply (Set.ncard_le_one (bound n)).mpr
    rintro ⟨w,x,y,z⟩ p ⟨W,X,Y,Z⟩ q
    change w^2+x^3+y^4+2*z^4=n at p
    change W^2+X^3+Y^4+2*Z^4=n at q
    have eq := (same w x y z p).trans (same W X Y Z q).symm
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    have e : w^2=W^2 := by omega
    rw [← Nat.sqrt_eq' w,e,Nat.sqrt_eq']
  omega

-- The 49-bit lanes encode scaled tuples off the inherited lattice.
set_option maxRecDepth 4000 in
lemma blocks : ∃ L U : List (ℕ × ℕ),
    L.map Prod.fst=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97] ∧
    U.map Prod.fst=[14,15,21,22,23,62,71,78,87,136,216,405,437,448,477,535,583,591,623,671,696,885,950,1046,1135,1206,1208,1248,1317,2288,2383,2543,3167,3717,3974,6847,7918,8328,9096,21935] ∧
    ∀ t ∈ L, ∀ u ∈ U,
      let p := t.1
      let C := t.2
      let i := u.2
      let m := u.1
      let c := C/2^(49*i)
      let j := c/140737488355328%4
      let w := p^(2*j)*(c%2097152)
      let x := p^((4*j+2)/3)*(c/2097152%4096)
      let y := p^j*(c/8589934592%1024)
      let z := p^j*(c/8796093022208%16)
      w^2+x^3+y^4+2*z^4=p^12*m ∧ (w%p^6≠0 ∨ x%p^4≠0 ∨ y%p^3≠0 ∨ z%p^3≠0) := by
  refine ⟨[(2,0x8418007000444200013800292101009400165180804a0009e8005007000a4c0068018002ee103005c000f1301a01e00071800100b00061c00580380025e10100140017d200a0060008d800501300025c0058058000b6002c01c0007f30020260002b9c0000f000244401809800096000404c0002b080401a0005280070030002dc001805800156002401c0005f000a0060005d900500b00022c20300280013a100803c00029080400a000528402007000264002805800036300001400055000600e0001988010070000ba2018058001c6000c01c0001f080400a0000a8400005000054401801800035100c0240003b00020060000d),
    (3,0x8403051000d5c203003800d66107005c00133081002200315840902e000fd42000040008da102402c004370812022001e59009017000c9c20100d8005ba101001c0035b101a0180010e840c00f00084c2048018004ba1004044002410802034000c6840200c0008d420700800028a200004c001c5100000c000ec840f0010001ec2008088002f61024044001470812022000a184040130004b44010058002ea102403c00119100e02200087840c00d0002542018038002022000014000cf081200000016900200700022c20180200012a1008018000850802010000128402000000154203000800052100c0180002d080000c00016),
    (5,0x8017071004dec00d0290018920080158007b900380320080f942404d001195407024800ad6000c130002cd0022082002d3a801041000ddc01001580034200340ec004c9003a0380004e800d02f000f14006005800d56007404400129000e03200319940e0080018740058108009e20004020005cd000402600279a81000b0011e400700780090af010074002fd000800e0025a80070090011eca0381280032e000407c002d5000400a0020aa807018000c94a0400c80038e002c01c0020d0006002000e9940700f000542a11809804fc5a06c1440192d280e00800066940200c0001f400380200019a000802c00069000e01200034),
    (7,0x842204300db4421580b8042ea2018228009e108440540102e841105d00665c81a0118015b6101812401375084e05a0086d8c19015004a4c40080d8024ee10200ac0115b083202e00667840604b00066c401024800696104805400ce7084e04a000ef841103d001ca42130020006ea20140e000765080801600509840103d0004ac208813000fda307c0380056508020180049a880500300236c20c807800d5e30140bc0049d100a038003b2880501d001bfc209001800a0e2040084000c3101e0360008f840f0150008644028098005761010034002db081e00a0003d840600400071480280000037a102c00800125180800c000b2),
    (11,0x845b116007df4402072801036108c0fc054c108641a400aea840d0320136b4618038805f0e103422c026f308900c600b9a840d02900bcaca168130055da10a420c0130d0880072002ac841e06f00309c40783480229a10400c401f8b08160e200357842f035005cb440900f80395e208408001a65100c04c00c18901905f00015c20f825001e3a30000dc01469080606200a83882604d001aa441280500234a209410400a15103809e002588403003004c1c20e0038018ee100809c0090b083e012002499c1602200157420180c000eba102c04400729080c03e000588c0b019000b8460000c8005c2100c018003a5081a002001a4),
    (13,0x808b0f10107bc00b03980f1f6001407c07865009202a036ea8c6504701233c00801c80a4a6005c31c00e7b0026062024cf802606700ea94601845005afa00102ac00497000e0ee00f7b800e04c00aae401003180475610f015c01c17081810a00542803b05d00547401002880446e00c40a0021c500200a400de4841906a0038b420d83100230a003810c01c1900280d6002f0843904700085c00402a80251a00c802c013f7000403200db0800602d0064b401000500235200300e80090100460520012980230250008340118108003d60080084003f3000c03e00206880301900146400381000067a10640380005d003200200060),
    (17,0x80200030539340158ad8069fa02003f805f39008c29a00c1580040d3027a7403106a8087ae01f800403bb5004611a03953800f0dd00a7dc01881280d8be1160134056c700b204601aa5801e04c01322400d0250097220190014006a7002401e0260084030ab00300400e82e807df2003404c0431b004800e01d59800506500c1fc01280e806e3611341380135d000403601b2a884506d00010c00e03c802f2a10581f400f97002a0280177e801802d00b0a460482e8020a2008014800791285007a00398842003a002dd401500b801942002c0a400f9d002c0160050a840c02300209c21000f8006fa00640940004328300440019a),
    (19,0x84be00b04d07443b0b280b01e22380540cb83080017c0754a88750df02b6bc43e003810626102400c0abf318b815e03c6c886206d01c9c442d873802b9610043bc030a908a2156016a38843059016314a2182180b33a10082a003ffd08360ec02a1a845e05800d254204856804eca102823403d8d081212e013a4843a05b00f5b422a83080355610c424801b35085000e021788c51054007ab4425821004e3a113807c023a318720e601057902406700ac2420e82b803c62205418400365102607e009ed840e04a0030b4212808002a3a10600c80121d102400a006a48c18021002a8c20f0168006ea302c03800abd0848022000e3),
    (23,0x84480a30977044310ed001e6241282c816c01113233e0131a84bf05a02e91422105281eb9621942740e363090619c04d36841e0c302d6642258250186ea108c28c0b569081a06e04a9984130df012f14226071805d4e10682d406eab106c1d2010a8841309d01bde441881d80f9b2109c27c0609b08d210e00fee844b07e0147f4205057806faa119c114034931872150019c68407015017e1cc148550041aa115408c042611046130018b6840b01f014bac226009805116104006c02fdf08200b600a4c840b025008e0420a005804552102c0440206d080601a009df840d02d003ec480f005802312302c0d4006cf1010046006af),
    (29,0x807b2090ce8dc01412981187600d0218253a9005019211e0b809e00707edf406a05881882e001c6dc0677b21a006e04a768052077050a3400b07b82280a004024c13133001c09a0765e800e10c0232e400a03301c06200281040e31b0868222037fc80330b902dc8420d052016c4a00840a00c2fd000c0b6054b9848909200b0f40400598025e2008406409f6b000a1e2009e58c0905702505c20d02d81155a40dc21c0781d00920d003d86803201d020a7401203500a8b2004001804c99001c09e01ad6804d035007bd4201808006e9a009006403277001007e00bba881e04100516c00082800011a20e402400167000602200c34),
    (31,0x841c23b0eb12441a93c8167a220909840ccdb088c1a4146da84440f70953142030a68311362204654102b3203038202a8084551a200b17420e01382dc9a10345ec0a1211062238057628c3a14b0080fc21607d81859611a84f4000e708660d407bce8889103010ee422308a80d9e622140300af7508821c603f44843f06202ed3423e866807d2620b040401f1908e20da04785840903d02b1ac21503481391a10583ac01a23080605e04e2988130b001bf5442c03100a422105c27c0069508aa0a800c36841c00e0107f420c80a007dea50681d8012ed2064092006b08419051003a14412826801cae102c06801c7d081008c005ea),
    (37,0x80d42bb13daa401b0eb0703020114a1c246c500ee1f21cf5084131860c971406e10080a3fe00888d40856500c035e0d1ee807100108482c02e87c83c5be002878c0553700200c20c0bc808e17300ccdc032071028b3202083c412a2f08ce15c0a6a28081145027b5404989081406201441401382d100e28601da48015139015a4c24a83f817e66027c3a40056300262020542f80ac01701603400288f00534a007442c05aa90042200036d6800104003577403b05500546200802d802b59001614200b79803d05901422460184a00389a00741a40429908160ce0065f841204000af3400f82e00307a108816400681001c0420137b),
    (41,0x808601b1e4fd402c94987329a0098cdc0cb1700a65a2145e2813514d0b65bc017934826fea00645302e545001838e1169c804e0fb09d79408b04b81850211ec6f41902900622800be428028017073efc0010d500f402104836c1aa4719921f6076e9801c19501db7c2070c9800f3e004c62002b7d007003e0acbf84290a3050e6ca1086982433600e451407c0708521e00803e8c1901304becc018811823c0e011007c1137b00740d2085f6844b11102099c03f00f0127520018338027c108580aa03988841600601cfb461501280da7231581c803c65003005e01e5c801701900f49401a80a006fba10880340320100620ba00388),
    (43,0x84343731a011422a02b8abfee143029c4a3bb0a6c524123ea842c0e712766422a154003e6a115c66c3000f08d22f21660d84540530b555422a818857d5e245017015c29087e1560ff4f842c01707f83c67a827815f621108724000af109402a0f26084251990311c422189282d3da32680d41833d112002c0ac748475002059a5445009880f94a13341b806db540a21be095ef842915c00751441380302768a100041c0d5df08a80520944c88470ec03709424003b81378e224003802e21082c1560236a845c09e009d942168588006ce115811805d45289e080014d2840a070007834409808808416414407c0149b205e0460190e),
    (47,0x84f91d52647ec26f9d7830d4a15b094c380ff0a043da29451843f035164e2c2020f80721fa1120ac4198cd099e3841796a846716d0c36bc21205d867e6221205d02d97911be2600c87288c515106712443a84c848ae210902f4246db10ba1c6111d3843a1ac0494944118e18118b222f455410c3f08a00f60df4d847400b06ca04634832834516102c4a813c6518682de0589684130740626142048b380c146132824c096a720a61e809246907b09c04d5d441d85a81afaa21482e808ae128b61880059e8c3b0490248d460285280b5c611d807405103084a10000d6a8429081003b9440d83a00538a511c034035f3082000a02045),
    (53,0x858f5760699940111990c9f1201589c8700b901208220b993840c2f91560a40098d08a1fc2026c0b052c9d009c076268e88c842690a706465b04c8813f2139c3f43a7cd018e0ee16d1180f004309da1c61090a825e3a34a80d013aad21d20e212cdb80bc1f102b93c2378db8343a2004477011615001c31c0b524805e1bb03030400e04784360a90b84f41a9cd088222e0e4d1888715105440c01c0ce80467a40803f0194e100f61de0c325800a151042ba402885b823b3a01083180c611011215202295802e0d101605c031830813e9e10c42fc05379000a11201a43804903101706401481000c65a10b409c0525b1034032028d1),
    (59,0x849166a07ddf44ca20e8765fe22b0c3482f530a5428247a4184ef31e1b385462e1420af93a24743605efe50ace5321038b880a2f508d1e424089d09fc9a21f0b302549911682be1b23c841a1870d250c68f8cd83bdba11d83a0391dd100a32e18237849520907900426711200117a123c00c3191b11e23720011a844116109114c218819054c6a73f45b80665508d61201411a84960fb08ab5428300081fea24104404206c5080a346078bb8c4311b0745fc22b8af802e1210681bc1353f092e1220498b845607203759425004780590220c813c0d10b086409e03cf0845207401635440382400ee3a11c40c401acf086c104015ee),
    (61,0x811a5d72556b401390d94d2920798d8844e29038a3423d53881c70c91bb02c06e8948dca020220b745061501906c60c32081901470a8e344cb0db81924a058816c3da0701563581b66e801623c0958e406008d8737be23b83e436b23028e30206e7f813e199011d0c044090867fd600905b42f0d5081c02217f7580dd1b904fe5c05a0c983a76211a415c2bbb300f20a21598d801a1ef005b5425282284aa6600086ec0ea5701502720e338807d01f08f03c0620550220b20048208146b920b81fe02b0e84150db028ed402580081e1f6103c36c07345005a1520116f886806901520c003014810882113808406569005610201e20),
    (67,0x84fb3494d078c53419a82e1fe4478878bd66908ac4345e42e84a931e2732b480595b8ea5a2157caec5db8711583da39364849d15e1aadb446e1ae834b5215c84dc4dbdb090a196271cd8cb528f08d7c425689388ff221004af41112d117252e0b62384fe1c00cbd5424507e081f4a239c6e42eefb112c2f4184ac84292360484b4256883063d8a12648880a6c5081c3661346688ec1350937c42300f48282e211d86fc1a10f118212214bc988d11c400fdf445302e83a196229c05415a11081e0000a38e883a0a704502c20408180ff2a11cc2e40c739082e06805336841a09101e2bc41a05b8023d2109c28801e5d083a03204168),
    (71,0x84e97ae0eeb344601a51a6c121554e5cb8a5521900066d13984ca20f311f7460212e91d27e31fd0fc1ac470a9c5e62f438855e2331776a425b1098d7cb213b44fc7012d09585b21168e84b127f0d7cb42be0c58483a61194ae4275ed090252c15caa84b629c0805f420f13a04f11a35047fc17e9709564361274484f706d0e0b6c26f09f866e0a132c3a83665508122501bcee85110650ae56c48788a8468c621642543369d302022e17dfe892515001d85462b85b84507a126422c19741118009a06fd28c8a0e20373d4613892005b6a1184154128d110f6156002f1842e07802897421285b80999e117c214059ff085007c047a2),
    (73,0x803339d5bc44c00d01d1f05120788ae8c1e7900f4aba2e1f980121cb34d7740b917e8f20b602d476c97ceb019054e3e79c816c38703af0445300d8fc9ca0454a5c5ef3100e20562f1bb88d213f15895c02a8df8a2a12048c3a44ef7502c23ca165838d9a02404a3540a001287d666018434c4c34f008848e11bcd844b0e310745c2178dd06831a024029c3dca111204a606aea80e00830da77446b89705eaca24443dc26091009a0f01b05280b220502788440f05d0497e200e44cc145d500b619a0a47d849e10e01851403188a812c06013c47402c19302e04a06387841e07002c99400b835815fb6012826c0570d00d008a03e93),
    (79,0x85bd54d5ff18c20281fa4541a39953fc414dd085249a83fc485db0ae38a6742c20b015e4fa3878d043747d0c060fa3821184283771994d430a8e104472a238c2848f4d909e842a2e30085ad1170dee3445899483f9a215289a03f00d189066e02ece8c4710518340424716a04f6da20540705aa750a8a3de137ca8d132760324744308458972de14049781004509ce4ba0be0585650b807d1b429a8e782753610c84ec3bc03129e25a0ba3590d522802873422a0c98372e6102c4cc1acb909ca028062aa886b047068cb421b86802c2aa224c32c1184910b60260705188a903300ad2441385a812326111c0740b85f085006a05a03),
    (83,0x86897e2340154325953a0b242167541cd464113c26967f73686853a9234afc20e154189aaa125d38c387d309628fc2518684e71ba289c1429b83493a63e16ece6c21d9509e41223b360903637d014cbc4d493a83e24216d8350446dd0a0e18435c0a84072ed0ed55445e8db8bb4e223844a45e41b10240342c5ec8cd010b1491b42050158a7e6a11c48c837ff508923a221e9984b01e30efd5443085309167a112005c4726b21364d2064db8816247066dc421a88185b9da141039c0e54f386406e0fa6484200760749b444a08082594a11042e417ea918ea0e206d67884006f03b0ac256821808826217c25c0910b11300be01e1f),
    (89,0x80c039b8b71b403537d0f62d202c199cafd9b020ac425e0be84615ee29f754033a9c8ba9da005ccecd0ceb02d48ce38cdc845b4be01eb5404416b94b2220864d1c2b38902925f82b24680a610721a2bc01800b90cd7604e8cf43c47b002a56a31ca580b407d1efaac0731ae8002ce030428c7135301280d432acc80890bd18c2fc02e17b809dc2129863455a0900f626a2cd5989031b511f50c05b91f06adda05e46dc097e909ea2922314781431780c14d487008105f37200b857c21673017628a086378cea05e0535d406a0078302f212482081bcb500881de038288c210b703865400687600bdea518c12c0de03006a0420730a),
    (97,0x82a1a0526904c0c30e3b5a97e0298479a2661086af0619d30860d5f334dc8c016908a374aa007d7203b04500988066635a815333d3050dc29fa798384862200710d6b1902228200ab76818216c234be404908793bc6e072c884697e509723c648947800739d0f5be420511d8faf7e018858484d1501222963a9f6852b1a219b3542ce92584e5f6029c5146b36f029259a0fb67805b2fd07978c60017383041a1164954433b9035a0e010b3a80530dc16c37422010a840e8e03285fc2244b183620812e7e842a183045e0c02a0ad82da0a01705f403897016607a07ac184be0bb00637c03d0308266fa00183bc00f09201a16a064ac)],
    [(14,0),(15,1),(21,2),(22,3),(23,4),(62,5),(71,6),(78,7),(87,8),(136,9),(216,10),(405,11),(437,12),(448,13),(477,14),(535,15),(583,16),(591,17),(623,18),(671,19),(696,20),(885,21),(950,22),(1046,23),(1135,24),(1206,25),(1208,26),(1248,27),(1317,28),(2288,29),(2383,30),(2543,31),(3167,32),(3717,33),(3974,34),(6847,35),(7918,36),(8328,37),(9096,38),(21935,39)],rfl,rfl,?_⟩
  decide +kernel

lemma smallLift (m p : ℕ) (hm : m ∈ ({0,14,15,21,22,23,62,71,78,87,136,216,405,437,448,477,535,583,591,623,671,696,885,950,1046,1135,1206,1208,1248,1317,2288,2383,2543,3167,3717,3974,6847,7918,8328,9096,21935} : Finset ℕ)) (mpos : 0 < m)
    (hp : Nat.Prime p) (bound : p ≤ 100) : ∃ w x y z : ℕ, w^2+x^3+y^4+2*z^4=p^12*m ∧ (w%p^6≠0 ∨ x%p^4≠0 ∨ y%p^3≠0 ∨ z%p^3≠0) := by
  have pp : p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97] : List ℕ) := by
    have h : ∀ i : Fin 101, i.val.Prime → i.val ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97] : List ℕ) := by
      decide +kernel
    exact h ⟨p,by omega⟩ hp
  have mm : m ∈ ([14,15,21,22,23,62,71,78,87,136,216,405,437,448,477,535,583,591,623,671,696,885,950,1046,1135,1206,1208,1248,1317,2288,2383,2543,3167,3717,3974,6847,7918,8328,9096,21935] : List ℕ) := by
    simpa [ne_of_gt mpos] using hm
  obtain ⟨L,U,l,u,h⟩ := blocks
  rw [←l] at pp
  rw [←u] at mm
  obtain ⟨⟨_,C⟩,g,rfl⟩ := List.mem_map.mp pp
  obtain ⟨⟨_,i⟩,f,rfl⟩ := List.mem_map.mp mm
  exact ⟨_,_,_,_,h _ g _ f⟩

lemma twins (n : ℕ) : 1 < a n ↔
    let hit := fun (u : ℕ × ℕ × ℕ) =>
      let r := u.1^3 + u.2.1^4 + 2*u.2.2^4
      r ≤ n ∧ IsSquare (n-r)
    ∃ i j, i ≠ j ∧ hit i ∧ hit j := by
  rw [a,Set.one_lt_ncard (bound n)]
  constructor
  · rintro ⟨⟨w,x,y,z⟩,e,⟨W,X,Y,Z⟩,f,ne⟩
    change w^2+x^3+y^4+2*z^4=n at e
    change W^2+X^3+Y^4+2*Z^4=n at f
    refine ⟨(x,y,z),(X,Y,Z),?_,?_,?_⟩
    · intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      have eq : w^2=W^2 := by omega
      apply ne
      rw [← Nat.sqrt_eq' w,eq,Nat.sqrt_eq']
    · exact ⟨by dsimp;omega,w,by dsimp; rw [←pow_two]; omega⟩
    · exact ⟨by dsimp;omega,W,by dsimp; rw [←pow_two]; omega⟩
  · rintro ⟨⟨x,y,z⟩,⟨X,Y,Z⟩,ne,⟨l,w,e⟩,⟨L,W,f⟩⟩
    dsimp only at l L e f
    rw [←pow_two] at e f
    exact ⟨(w,x,y,z),by change w^2+x^3+y^4+2*z^4=n;omega,
      (W,X,Y,Z),by change W^2+X^3+Y^4+2*Z^4=n;omega,fun h => ne (congrArg Prod.snd h)⟩

lemma lift_iff (m p : ℕ) (hm : m ∈ ({0,14,15,21,22,23,62,71,78,87,136,216,405,437,448,477,535,583,591,623,671,696,885,950,1046,1135,1206,1208,1248,1317,2288,2383,2543,3167,3717,3974,6847,7918,8328,9096,21935} : Finset ℕ)) (hp : 0 < p) :
    1 < a (p^12*m) ↔ ∃ w x y z : ℕ, w^2+x^3+y^4+2*z^4=p^12*m ∧ (w%p^6≠0 ∨ x%p^4≠0 ∨ y%p^3≠0 ∨ z%p^3≠0) := by
  have uni := listed_singletons m hm
  have he : 0 < a m := by omega
  obtain ⟨⟨i,j,k,l⟩,h⟩ := (Set.ncard_pos (bound m)).mp he
  change i^2+j^3+k^4+2*l^4=m at h
  have hr : (p^6*i)^2+(p^4*j)^3+(p^3*k)^4+2*(p^3*l)^4=p^12*m := by rw [dilate,h]
  rw [a,Set.one_lt_ncard (bound _)]
  constructor
  · rintro ⟨⟨w,x,y,z⟩,e,⟨W,X,Y,Z⟩,f,ne⟩
    by_contra bad
    have same (w x y z : ℕ) (e : w^2+x^3+y^4+2*z^4=p^12*m) :
        (w,x,y,z)=(p^6*i,p^4*j,p^3*k,p^3*l) := by
      have t : ¬(w%p^6≠0 ∨ x%p^4≠0 ∨ y%p^3≠0 ∨ z%p^3≠0) := fun g => bad ⟨w,x,y,z,e,g⟩
      push Not at t
      obtain ⟨a,rfl⟩ := Nat.dvd_of_mod_eq_zero t.1
      obtain ⟨b,rfl⟩ := Nat.dvd_of_mod_eq_zero t.2.1
      obtain ⟨c,rfl⟩ := Nat.dvd_of_mod_eq_zero t.2.2.1
      obtain ⟨d,rfl⟩ := Nat.dvd_of_mod_eq_zero t.2.2.2
      rw [dilate] at e
      have eq := mul_left_cancel₀ (pow_ne_zero 12 (ne_of_gt hp)) e
      have up := (Set.ncard_le_one (bound m)).mp (le_of_eq uni)
      have g := up (a,b,c,d) eq (i,j,k,l) h
      simp only [Prod.mk.injEq] at g
      rw [g.1,g.2.1,g.2.2.1,g.2.2.2]
    exact ne ((same _ _ _ _ e).trans (same _ _ _ _ f).symm)
  · rintro ⟨w,x,y,z,e,ne⟩
    refine ⟨(w,x,y,z),e,(p^6*i,p^4*j,p^3*k,p^3*l),hr,?_⟩
    intro g
    simp only [Prod.mk.injEq] at g
    simp [g.1,g.2.1,g.2.2.1,g.2.2.2] at ne

lemma nonexception (sol : type_of% @OMA.S_oeis_a262827.main) (n : ℕ)
    (h : 21935 < n) : 1 < a n := by
  obtain ⟨pos,exc⟩ := sol n
  by_contra bad
  have := size (exc (by omega))
  omega

theorem necessary (sol : type_of% @OMA.S_oeis_a262827.main) : H1 ∧ H2 := by
  constructor
  · intro n hn _
    exact (twins n).mp (nonexception sol n (by omega))
  · intro m p hm pos hp _
    apply (lift_iff m p hm hp.pos).mp
    apply nonexception sol
    have lo := (size hm).2
    have := Nat.mul_le_mul (Nat.pow_le_pow_left hp.two_le 12) (by omega : 14 ≤ m)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262827.main := by
  intro h k n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 2500000
    · exact finite_range n small
    have big : 1 < a n := by
      by_cases prim : ∀ p : ℕ, Nat.Prime p → ¬p^12 ∣ n
      · exact (twins n).mpr (h n (by omega) prim)
      push Not at prim
      obtain ⟨p,hp,m,e⟩ := prim
      have pos : 0 < m := by
        by_contra bad
        have : m=0 := by omega
        rw [this,mul_zero] at e
        omega
      have pow : 1 < p^12 := by have := Nat.pow_le_pow_left hp.two_le 12;omega
      obtain ⟨lo,exc⟩ := ih m (by rw [e];exact lt_mul_of_one_lt_left pos pow)
      rw [e]
      by_cases g : a m = 1
      · apply (lift_iff m p (exc g) hp.pos).mpr
        by_cases l : p ≤ 100
        · exact smallLift m p (exc g) pos hp l
        · exact k m p (exc g) pos hp (by omega)
      have := grow m p hp.pos
      omega
    exact ⟨by omega,fun eq => by omega⟩

end OMA.R_oeis_a262827_R1
