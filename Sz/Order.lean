module
public import Sz.Base
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finite.Perm

/-!
The order upper bound is a two-stage transversal computation.
An explicit 64-row table of translations suffices. For each transition
we compare the images of **all** 65 points in the kernel.
-/
namespace Sz
namespace Order
set_option maxRecDepth 4000
set_option maxHeartbeats 8000000

def B : Subgroup P := Subgroup.closure {T, D}

def transTable : Nat := 0x4006070405020300010b0a09080f0e0d0c17161514131211101a1b18191e1f1c1d242526272021222329282b2a2d2c2f2e353437363130333238393a3b3c3d3e3f4007060504030201000a0b08090e0f0c0d16171415121310111b1a19181f1e1d1c252427262120232228292a2b2c2d2e2f343536373031323339383b3a3d3c3f3e40040506070001020309080b0a0d0c0f0e151417161110131218191a1b1c1d1e1f26272425222320212b2a29282f2e2d2c37363534333231303a3b38393e3f3c3d40050407060100030208090a0b0c0d0e0f141516171011121319181b1a1d1c1f1e27262524232221202a2b28292e2f2c2d36373435323330313b3a39383f3e3d3c4002030001060704050f0e0d0c0b0a090813121110171615141e1f1c1d1a1b181920212223242526272d2c2f2e29282b2a31303332353437363c3d3e3f38393a3b4003020100070605040e0f0c0d0a0b080912131011161714151f1e1d1c1b1a191821202322252427262c2d2e2f28292a2b30313233343536373d3c3f3e39383b3a4000010203040506070d0c0f0e09080b0a11101312151417161c1d1e1f18191a1b22232021262724252f2e2d2c2b2a292833323130373635343e3f3c3d3a3b38394001000302050407060c0d0e0f08090a0b10111213141516171d1c1f1e19181b1a23222120272625242e2f2c2d2a2b282932333031363734353f3e3d3c3b3a39384009080b0a0d0c0f0e05040706010003021a1b18191e1f1c1d16171415121310112f2e2d2c2b2a292823222120272625243c3d3e3f38393a3b30313233343536374008090a0b0c0d0e0f04050607000102031b1a19181f1e1d1c17161514131211102e2f2c2d2a2b282922232021262724253d3c3f3e39383b3a3130333235343736400b0a09080f0e0d0c070605040302010018191a1b1c1d1e1f14151617101112132d2c2f2e29282b2a21202322252427263e3f3c3d3a3b38393233303136373435400a0b08090e0f0c0d060704050203000119181b1a1d1c1f1e15141716111013122c2d2e2f28292a2b20212223242526273f3e3d3c3b3a39383332313037363534400d0c0f0e09080b0a01000302050407061e1f1c1d1a1b181912131011161714152b2a29282f2e2d2c272625242322212038393a3b3c3d3e3f3435363730313233400c0d0e0f08090a0b00010203040506071f1e1d1c1b1a191813121110171615142a2b28292e2f2c2d262724252223202139383b3a3d3c3f3e3534373631303332400f0e0d0c0b0a090803020100070605041c1d1e1f18191a1b101112131415161729282b2a2d2c2f2e25242726212023223a3b38393e3f3c3d3637343532333031400e0f0c0d0a0b080902030001060704051d1c1f1e19181b1a111013121514171628292a2b2c2d2e2f24252627202122233b3a39383f3e3d3c373635343332313040121310111617141519181b1a1d1c1f1e04050607000102030f0e0d0c0b0a090835343736313033323e3f3c3d3a3b3839232221202726252428292a2b2c2d2e2f40131211101716151418191a1b1c1d1e1f05040706010003020e0f0c0d0a0b080934353637303132333f3e3d3c3b3a3938222320212627242529282b2a2d2c2f2e4010111213141516171b1a19181f1e1d1c06070405020300010d0c0f0e09080b0a37363534333231303c3d3e3f38393a3b21202322252427262a2b28292e2f2c2d4011101312151417161a1b18191e1f1c1d07060504030201000c0d0e0f08090a0b36373435323330313d3c3f3e39383b3a20212223242526272b2a29282f2e2d2c4016171415121310111d1c1f1e19181b1a00010203040506070b0a09080f0e0d0c31303332353437363a3b38393e3f3c3d27262524232221202c2d2e2f28292a2b4017161514131211101c1d1e1f18191a1b01000302050407060a0b08090e0f0c0d30313233343536373b3a39383f3e3d3c26272425222320212d2c2f2e29282b2a4014151617101112131f1e1d1c1b1a1918020300010607040509080b0a0d0c0f0e333231303736353438393a3b3c3d3e3f25242726212023222e2f2c2d2a2b28294015141716111013121e1f1c1d1a1b1819030201000706050408090a0b0c0d0e0f323330313637343539383b3a3d3c3f3e24252627202122232f2e2d2c2b2a2928401d1c1f1e19181b1a171615141312111009080b0a0d0c0f0e03020100070605043e3f3c3d3a3b383934353637303132332a2b28292e2f2c2d2021222324252627401c1d1e1f18191a1b161714151213101108090a0b0c0d0e0f02030001060704053f3e3d3c3b3a393835343736313033322b2a29282f2e2d2c2120232225242726401f1e1d1c1b1a191815141716111013120b0a09080f0e0d0c01000302050407063c3d3e3f38393a3b363734353233303128292a2b2c2d2e2f2223202126272425401e1f1c1d1a1b181914151617101112130a0b08090e0f0c0d00010203040506073d3c3f3e39383b3a373635343332313029282b2a2d2c2f2e23222120272625244019181b1a1d1c1f1e13121110171615140d0c0f0e09080b0a07060504030201003a3b38393e3f3c3d30313233343536372e2f2c2d2a2b282924252627202122234018191a1b1c1d1e1f12131011161714150c0d0e0f08090a0b06070405020300013b3a39383f3e3d3c31303332353437362f2e2d2c2b2a29282524272621202322401b1a19181f1e1d1c11101312151417160f0e0d0c0b0a0908050407060100030238393a3b3c3d3e3f32333031363734352c2d2e2f28292a2b2627242522232021401a1b18191e1f1c1d10111213141516170e0f0c0d0a0b0809040506070001020339383b3a3d3c3f3e33323130373635342d2c2f2e29282b2a27262524232221204023222120272625242c2d2e2f28292a2b363734353233303139383b3a3d3c3f3e02030001060704050d0c0f0e09080b0a171615141312111018191a1b1c1d1e1f4022232021262724252d2c2f2e29282b2a373635343332313038393a3b3c3d3e3f03020100070605040c0d0e0f08090a0b161714151213101119181b1a1d1c1f1e4021202322252427262e2f2c2d2a2b282934353637303132333b3a39383f3e3d3c00010203040506070f0e0d0c0b0a090815141716111013121a1b18191e1f1c1d4020212223242526272f2e2d2c2b2a292835343736313033323a3b38393e3f3c3d01000302050407060e0f0c0d0a0b080914151617101112131b1a19181f1e1d1c40272625242322212028292a2b2c2d2e2f32333031363734353d3c3f3e39383b3a060704050203000109080b0a0d0c0f0e13121110171615141c1d1e1f18191a1b40262724252223202129282b2a2d2c2f2e33323130373635343c3d3e3f38393a3b070605040302010008090a0b0c0d0e0f12131011161714151d1c1f1e19181b1a4025242726212023222a2b28292e2f2c2d30313233343536373f3e3d3c3b3a393804050607000102030b0a09080f0e0d0c11101312151417161e1f1c1d1a1b18194024252627202122232b2a29282f2e2d2c31303332353437363e3f3c3d3a3b383905040706010003020a0b08090e0f0c0d10111213141516171f1e1d1c1b1a1918402c2d2e2f28292a2b22232021262724253b3a39383f3e3d3c353437363130333209080b0a0d0c0f0e07060504030201001e1f1c1d1a1b18191011121314151617402d2c2f2e29282b2a23222120272625243a3b38393e3f3c3d343536373031323308090a0b0c0d0e0f06070405020300011f1e1d1c1b1a19181110131215141716402e2f2c2d2a2b2829202122232425262739383b3a3d3c3f3e37363534333231300b0a09080f0e0d0c05040706010003021c1d1e1f18191a1b1213101116171415402f2e2d2c2b2a2928212023222524272638393a3b3c3d3e3f36373435323330310a0b08090e0f0c0d04050607000102031d1c1f1e19181b1a13121110171615144028292a2b2c2d2e2f26272425222320213f3e3d3c3b3a393831303332353437360d0c0f0e09080b0a03020100070605041a1b18191e1f1c1d14151617101112134029282b2a2d2c2f2e27262524232221203e3f3c3d3a3b383930313233343536370c0d0e0f08090a0b02030001060704051b1a19181f1e1d1c1514171611101312402a2b28292e2f2c2d24252627202122233d3c3f3e39383b3a33323130373635340f0e0d0c0b0a0908010003020504070618191a1b1c1d1e1f1617141512131011402b2a29282f2e2d2c25242726212023223c3d3e3f38393a3b32333031363734350e0f0c0d0a0b0809000102030405060719181b1a1d1c1f1e17161514131211104037363534333231303e3f3c3d3a3b383925242726212023222c2d2e2f28292a2b13121110171615141a1b18191e1f1c1d010003020504070608090a0b0c0d0e0f4036373435323330313f3e3d3c3b3a393824252627202122232d2c2f2e29282b2a12131011161714151b1a19181f1e1d1c000102030405060709080b0a0d0c0f0e4035343736313033323c3d3e3f38393a3b27262524232221202e2f2c2d2a2b2829111013121514171618191a1b1c1d1e1f03020100070605040a0b08090e0f0c0d4034353637303132333d3c3f3e39383b3a26272425222320212f2e2d2c2b2a2928101112131415161719181b1a1d1c1f1e02030001060704050b0a09080f0e0d0c4033323130373635343a3b38393e3f3c3d212023222524272628292a2b2c2d2e2f17161514131211101e1f1c1d1a1b181905040706010003020c0d0e0f08090a0b4032333031363734353b3a39383f3e3d3c202122232425262729282b2a2d2c2f2e16171415121310111f1e1d1c1b1a191804050607000102030d0c0f0e09080b0a40313033323534373638393a3b3c3d3e3f23222120272625242a2b28292e2f2c2d15141716111013121c1d1e1f18191a1b07060504030201000e0f0c0d0a0b080940303132333435363739383b3a3d3c3f3e22232021262724252b2a29282f2e2d2c14151617101112131d1c1f1e19181b1a06070405020300010f0e0d0c0b0a09084038393a3b3c3d3e3f303132333435363728292a2b2c2d2e2f202122232425262718191a1b1c1d1e1f101112131415161708090a0b0c0d0e0f00010203040506074039383b3a3d3c3f3e313033323534373629282b2a2d2c2f2e212023222524272619181b1a1d1c1f1e111013121514171609080b0a0d0c0f0e0100030205040706403a3b38393e3f3c3d32333031363734352a2b28292e2f2c2d22232021262724251a1b18191e1f1c1d12131011161714150a0b08090e0f0c0d0203000106070405403b3a39383f3e3d3c33323130373635342b2a29282f2e2d2c23222120272625241b1a19181f1e1d1c13121110171615140b0a09080f0e0d0c0302010007060504403c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203403d3c3f3e39383b3a35343736313033322d2c2f2e29282b2a25242726212023221d1c1f1e19181b1a15141716111013120d0c0f0e09080b0a0504070601000302403e3f3c3d3a3b383936373435323330312e2f2c2d2a2b282926272425222320211e1f1c1d1a1b181916171415121310110e0f0c0d0a0b08090607040502030001403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100

def act (i : Fin 64) (x : Fin 65) : Fin 65 :=
  ⟨(atByte transTable (65 * i.val + x.val)) % 65, Nat.mod_lt _ (by decide)⟩

def actIndex (g : P) (i : Fin 64) : Fin 64 :=
  ⟨(g i.castSucc).val % 64, Nat.mod_lt _ (by decide)⟩

theorem act_zero : ∀ x, act 0 x = x := by decide +kernel

theorem act_shift : ∀ i x, T (act i x) = act (actIndex T i) x := by decide +kernel

theorem act_diag : ∀ i x, D (act i x) = act (actIndex D i) (D x) := by decide +kernel

theorem shift_mem : T ∈ B := Subgroup.subset_closure (by simp)
theorem diag_mem : D ∈ B := Subgroup.subset_closure (by simp)

/-- The translation table can be reached using only T and D. -/
def Reach (i : Fin 64) : Prop := ∃ u : B, ∀ x, (u.val x) = act i x

theorem reach_shift (i : Fin 64) (h : Reach i) : Reach (actIndex T i) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨⟨T * u.val, B.mul_mem shift_mem u.property⟩, ?_⟩
  intro x
  change T (u.val x) = _
  rw [hu, act_shift]

theorem reach_diag (i : Fin 64) (h : Reach i) : Reach (actIndex D i) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨⟨D * u.val * D⁻¹, B.mul_mem (B.mul_mem diag_mem u.property)
    (B.inv_mem diag_mem)⟩, ?_⟩
  intro x
  change D (u.val (D⁻¹ x)) = _
  rw [hu, act_diag]
  exact congrArg _ (D.apply_symm_apply x)

theorem reach_all : ∀ i, Reach i := by
  have h0 : Reach 0 := ⟨1, fun x => (act_zero x).symm⟩
  have h8 : Reach 8 := reach_shift 0 h0
  have h1 : Reach 1 := reach_shift 8 h8
  have h16 : Reach 16 := reach_diag 8 h8
  have h9 : Reach 9 := reach_shift 1 h1
  have h7 : Reach 7 := reach_diag 1 h1
  have h26 : Reach 26 := reach_shift 16 h16
  have h32 : Reach 32 := reach_diag 16 h16
  have h23 : Reach 23 := reach_diag 9 h9
  have h15 : Reach 15 := reach_shift 7 h7
  have h3 : Reach 3 := reach_diag 7 h7
  have h17 : Reach 17 := reach_shift 26 h26
  have h53 : Reach 53 := reach_diag 26 h26
  have h44 : Reach 44 := reach_shift 32 h32
  have h24 : Reach 24 := reach_diag 32 h32
  have h29 : Reach 29 := reach_shift 23 h23
  have h35 : Reach 35 := reach_diag 23 h23
  have h6 : Reach 6 := reach_shift 15 h15
  have h19 : Reach 19 := reach_diag 15 h15
  have h11 : Reach 11 := reach_shift 3 h3
  have h2 : Reach 2 := reach_diag 3 h3
  have h27 : Reach 27 := reach_shift 17 h17
  have h39 : Reach 39 := reach_diag 17 h17
  have h59 : Reach 59 := reach_shift 53 h53
  have h62 : Reach 62 := reach_diag 53 h53
  have h33 : Reach 33 := reach_shift 44 h44
  have h48 : Reach 48 := reach_diag 24 h24
  have h22 : Reach 22 := reach_shift 29 h29
  have h54 : Reach 54 := reach_diag 29 h29
  have h47 : Reach 47 := reach_shift 35 h35
  have h14 : Reach 14 := reach_shift 6 h6
  have h4 : Reach 4 := reach_diag 6 h6
  have h25 : Reach 25 := reach_shift 19 h19
  have h34 : Reach 34 := reach_diag 19 h19
  have h18 : Reach 18 := reach_diag 11 h11
  have h10 : Reach 10 := reach_shift 2 h2
  have h5 : Reach 5 := reach_diag 2 h2
  have h50 : Reach 50 := reach_diag 27 h27
  have h43 : Reach 43 := reach_shift 39 h39
  have h52 : Reach 52 := reach_shift 59 h59
  have h42 : Reach 42 := reach_diag 59 h59
  have h49 : Reach 49 := reach_shift 62 h62
  have h45 : Reach 45 := reach_shift 33 h33
  have h31 : Reach 31 := reach_diag 33 h33
  have h56 : Reach 56 := reach_diag 48 h48
  have h28 : Reach 28 := reach_shift 22 h22
  have h36 : Reach 36 := reach_diag 22 h22
  have h60 : Reach 60 := reach_diag 54 h54
  have h20 : Reach 20 := reach_diag 14 h14
  have h12 : Reach 12 := reach_shift 4 h4
  have h55 : Reach 55 := reach_diag 25 h25
  have h46 : Reach 46 := reach_shift 34 h34
  have h37 : Reach 37 := reach_diag 18 h18
  have h21 : Reach 21 := reach_diag 10 h10
  have h13 : Reach 13 := reach_shift 5 h5
  have h61 : Reach 61 := reach_diag 50 h50
  have h38 : Reach 38 := reach_shift 43 h43
  have h58 : Reach 58 := reach_shift 52 h52
  have h57 : Reach 57 := reach_diag 52 h52
  have h63 : Reach 63 := reach_shift 49 h49
  have h51 : Reach 51 := reach_diag 31 h31
  have h40 : Reach 40 := reach_diag 56 h56
  have h41 : Reach 41 := reach_diag 60 h60
  have h30 : Reach 30 := reach_shift 20 h20
  refine Fin.forall_fin_succ.mpr ⟨h0, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h1, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h2, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h3, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h4, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h5, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h6, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h7, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h8, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h9, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h10, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h11, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h12, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h13, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h14, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h15, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h16, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h17, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h18, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h19, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h20, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h21, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h22, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h23, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h24, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h25, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h26, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h27, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h28, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h29, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h30, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h31, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h32, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h33, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h34, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h35, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h36, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h37, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h38, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h39, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h40, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h41, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h42, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h43, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h44, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h45, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h46, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h47, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h48, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h49, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h50, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h51, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h52, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h53, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h54, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h55, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h56, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h57, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h58, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h59, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h60, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h61, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h62, ?_⟩
  refine Fin.forall_fin_succ.mpr ⟨h63, ?_⟩
  exact fun i => Fin.elim0 i

noncomputable def U (i : Fin 64) : P := (reach_all i).choose.val

theorem U_mem (i : Fin 64) : U i ∈ B := (reach_all i).choose.property
theorem U_apply (i : Fin 64) (x : Fin 65) : U i x = act i x := (reach_all i).choose_spec x

theorem U_zero : U 0 = 1 := Equiv.Perm.ext fun x => (U_apply 0 x).trans (act_zero x)

theorem TU (i : Fin 64) : T * U i = U (actIndex T i) := by
  apply Equiv.Perm.ext
  intro x
  change T (U i x) = U (actIndex T i) x
  rw [U_apply, U_apply, act_shift]

theorem DU (i : Fin 64) : D * U i = U (actIndex D i) * D := by
  apply Equiv.Perm.ext
  intro x
  change D (U i x) = U (actIndex D i) (D x)
  rw [U_apply, U_apply, act_diag]

theorem D7 : D ^ 7 = 1 :=
  Equiv.Perm.ext (by decide +kernel)

theorem DJ : D * J = J * D ^ 6 :=
  Equiv.Perm.ext (by decide +kernel)

/-- A finite group needs no inverse step in the induction. -/
theorem close {S : Set P} {p : P → Prop} {x : P} (h : x ∈ Subgroup.closure S)
    (unit : p 1) (step : ∀ g ∈ S, ∀ y, p y → p (g * y)) : p x := by
  rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite] at h
  exact Submonoid.closure_induction_left (motive := fun y _ => p y) unit
    (fun g hg y _ => step g hg y) h

theorem decomp_B {x : P} (hx : x ∈ B) :
    ∃ i : Fin 64, ∃ k : Fin 7, x = U i * D ^ k.val := by
  refine close (S := {T, D}) (p := fun y => ∃ i : Fin 64, ∃ k : Fin 7, y = U i * D ^ k.val) hx ?_ ?_
  · exact ⟨0, 0, by simp [U_zero]⟩
  intro g hg y hy
  obtain ⟨i, k, rfl⟩ := hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · exact ⟨actIndex T i, k, by rw [← mul_assoc, TU]⟩
  · rw [← mul_assoc, DU, mul_assoc, ← pow_succ']
    by_cases h : k.val + 1 < 7
    · exact ⟨actIndex D i, ⟨_, h⟩, rfl⟩
    · exact ⟨actIndex D i, 0, by rw [show k.val + 1 = 7 by omega, D7]; simp⟩

theorem card_B_le : Nat.card B ≤ 448 := by
  let f : Fin 64 × Fin 7 → B := fun a =>
    ⟨U a.1 * D ^ a.2.val, B.mul_mem (U_mem a.1) (B.pow_mem diag_mem _)⟩
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨i, k, hk⟩ := decomp_B b.property
    exact ⟨(i, k), Subtype.ext hk.symm⟩
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_surjective f hf

/-- Representatives of 65 left cosets, indexed by the image of infinity. -/
noncomputable def R (i : Fin 65) : P :=
  if h : i.val < 64 then U ⟨i.val, h⟩ * J else 1

theorem R_inf : R 64 = 1 := by simp [R]

theorem R_cast (i : Fin 64) : R i.castSucc = U i * J := by simp [R]

def action (i x : Fin 65) : Fin 65 :=
  if h : i.val < 64 then act ⟨i.val, h⟩ (J x) else x

theorem R_apply (i x : Fin 65) : R i x = action i x := by
  unfold R action
  split
  · exact U_apply _ _
  · rfl

/-- The two coordinates of the residual B element in the J step. -/
def residual (i : Fin 65) : Fin 64 :=
  ⟨atByte 0x37061d0c2b1221383f2e05140b2219301f3625043b0a11280f162d1c033239202f0e3d241302311807260d341b3a2910271e153c332a0108173e352c231a0900 i.val % 64, Nat.mod_lt _ (by decide)⟩

def exponent (i : Fin 65) : Fin 7 :=
  ⟨atByte 0x5030004000405030502010302050301000206050002060501060601040505040001000103060306020604030304060201010404020200000203010504060000 i.val % 7, Nat.mod_lt _ (by decide)⟩

theorem act_rev : ∀ i x, J (action i x) =
    action (J i) (act (residual i) ((D ^ (exponent i).val) x)) := by
  decide +kernel

theorem JR (i : Fin 65) : J * R i = R (J i) * (U (residual i) * D ^ (exponent i).val) := by
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply, R_apply, U_apply, act_rev]

theorem TR (i : Fin 65) : ∃ j : Fin 65, ∃ b : P, b ∈ B ∧ T * R i = R j * b := by
  by_cases h : i.val < 64
  · let a : Fin 64 := ⟨_, h⟩
    refine ⟨(actIndex T a).castSucc, 1, B.one_mem, ?_⟩
    change T * R a.castSucc = _
    rw [R_cast, R_cast, ← mul_assoc, TU, mul_one]
  · exact ⟨64, T, shift_mem, by rw [show i = 64 by omega, R_inf, one_mul, mul_one]⟩

theorem DR (i : Fin 65) : ∃ j : Fin 65, ∃ b : P, b ∈ B ∧ D * R i = R j * b := by
  by_cases h : i.val < 64
  · let a : Fin 64 := ⟨_, h⟩
    refine ⟨(actIndex D a).castSucc, D ^ 6, B.pow_mem diag_mem _, ?_⟩
    change D * R a.castSucc = _
    rw [R_cast, R_cast, ← mul_assoc, DU, mul_assoc, DJ, mul_assoc]
  · exact ⟨64, D, diag_mem, by rw [show i = 64 by omega, R_inf, one_mul, mul_one]⟩

theorem step_R (g : P) (hg : g ∈ ({T, D, J} : Set P)) (i : Fin 65) :
    ∃ j : Fin 65, ∃ b : P, b ∈ B ∧ g * R i = R j * b := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl
  · exact TR i
  · exact DR i
  · exact ⟨J i, _, B.mul_mem (U_mem _) (B.pow_mem diag_mem _), JR i⟩

theorem decomp_Sz8 {x : P} (hx : x ∈ Sz8) :
    ∃ i : Fin 65, ∃ b : P, b ∈ B ∧ x = R i * b := by
  refine close (S := {T, D, J}) (p := fun y => ∃ i : Fin 65, ∃ b : P, b ∈ B ∧ y = R i * b) hx ?_ ?_
  · exact ⟨64, 1, B.one_mem, by rw [R_inf, mul_one]⟩
  intro g hg y hy
  obtain ⟨i, b, hb, rfl⟩ := hy
  obtain ⟨j, c, hc, e⟩ := step_R g hg i
  exact ⟨j, c * b, B.mul_mem hc hb, by rw [← mul_assoc, e, mul_assoc]⟩

theorem B_le : B ≤ Sz8 := by
  apply Subgroup.closure_mono
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢
  exact hg.imp_right Or.inl

theorem R_mem (i : Fin 65) : R i ∈ Sz8 := by
  unfold R
  split
  · exact Sz8.mul_mem (B_le (U_mem _)) (Subgroup.subset_closure (by simp))
  · exact Sz8.one_mem

theorem card_bound : Nat.card Sz8 ≤ 65 * Nat.card B := by
  let f : Fin 65 × B → Sz8 := fun a =>
    ⟨R a.1 * a.2.val, Sz8.mul_mem (R_mem _) (B_le a.2.property)⟩
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨i, b, hb, e⟩ := decomp_Sz8 x.property
    exact ⟨(i, ⟨b, hb⟩), Subtype.ext e.symm⟩
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_surjective f hf

end Order

/-- The explicit degree-65 model has at most 65 × 64 × 7 elements. -/
public theorem order_le : Nat.card Sz8 ≤ 29120 :=
  Order.card_bound.trans (Nat.mul_le_mul_left 65 Order.card_B_le)

/-- The subgroup generated by the two affine generators, inside the model. -/
public def H : Subgroup Sz8 := Order.B.subgroupOf Sz8

public theorem card_H (he : Nat.card Sz8 = 29120) : Nat.card H = 448 := by
  have eq : Nat.card H = Nat.card Order.B :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe Order.B_le).toEquiv
  have h₁ := Order.card_B_le
  have h₂ := Order.card_bound
  omega

end Sz
