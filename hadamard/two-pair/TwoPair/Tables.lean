module

public import TwoPair.Check

/-!
The coupled Holzmann–Kharaghani arrays of Schumer §9, with the even and odd
variables relabelled separately. The tables are adapted from coupled40.json
and coupled56.json, Austin Schumer, *Hadamard matrices of order 6852*,
https://hexagonmath.org/src/2612.04079v2 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/). The Lean kernel checks each
identity used in the proof, independent of the source of the data.
-/

@[expose] public section

namespace TwoPair
namespace ArrayData

/-- The bytes of each row run from right to left (column zero in the low byte).
Bits 0–1 are the even index and 2–3 the odd index. A set bit in position
4, 5 or 6 means that A, C or the direction, respectively, is negative.
The direction is the product AD in Schumer’s notation. -/
def unpack {n : ℕ} (rows : List ℕ) : Table n := fun i j =>
  let b := (rows.getD i.val 0) >>> (8 * j.val)
  { e := ⟨b % 4, Nat.mod_lt _ (by decide)⟩
    o := ⟨(b >>> 2) % 4, Nat.mod_lt _ (by decide)⟩
    a := if b &&& 16 = 0 then 1 else -1
    c := if b &&& 32 = 0 then 1 else -1
    rev := b &&& 64 != 0 }

def raw20 : List Nat :=
  [0x1e25253b0b414a4a74441b20200e3e11212f2f24,
   0x0b1e25253b44414a4a743e1b20200e212f2f2411,
   0x3b0b1e25257444414a4a0e3e1b20202f2f241121,
   0x253b0b1e254a7444414a200e3e1b202f2411212f,
   0x25253b0b1e4a4a74444120200e3e1b2411212f2f,
   0x7174447a7a1e0b3b252531010f0f040b30301e2e,
   0x7a7174447a251e0b3b25010f0f04312e0b30301e,
   0x7a7a71744425251e0b3b0f0f0431011e2e0b3030,
   0x447a7a71743b25251e0b0f0431010f301e2e0b30,
   0x74447a7a710b3b25251e0431010f0f30301e2e0b,
   0x3b1e2e000011212f2f240e1b2b3535717a7a4474,
   0x003b1e2e00212f2f2411350e1b2b3574717a7a44,
   0x00003b1e2e2f2f24112135350e1b2b4474717a7a,
   0x2e00003b1e2f2411212f2b35350e1b7a4474717a,
   0x1e2e00003b2411212f2f1b2b35350e7a7a447471,
   0x31010f0f042b0e3e10104144744a4a0e35352b1b,
   0x010f0f0431102b0e3e104a4144744a1b0e35352b,
   0x0f0f04310110102b0e3e4a4a4144742b1b0e3535,
   0x0f0431010f3e10102b0e744a4a4144352b1b0e35,
   0x0431010f0f0e3e10102b44744a4a4135352b1b0e]

def raw28 : List Nat :=
  [0x7a4a4a4f4a71741f2f2f1a2f142115252530252e3b0e2b2005202010,
   0x747a4a4a4f4a71211f2f2f1a2f143b15252530252e2b20052020100e,
   0x71747a4a4a4f4a14211f2f2f1a2f2e3b152525302520052020100e2b,
   0x4a71747a4a4a4f2f14211f2f2f1a252e3b15252530052020100e2b20,
   0x4f4a71747a4a4a1a2f14211f2f2f30252e3b1525252020100e2b2005,
   0x4a4f4a71747a4a2f1a2f14211f2f2530252e3b152520100e2b200520,
   0x4a4a4f4a71747a2f2f1a2f14211f252530252e3b15100e2b20052020,
   0x2f11241f2a1f1f7a74714a4f4a4a2e0b002500003005353520353e2b,
   0x1f2f11241f2a1f4a7a74714a4f4a0b00250000302e2b05353520353e,
   0x1f1f2f11241f2a4a4a7a74714a4f00250000302e0b3e2b0535352035,
   0x2a1f1f2f11241f4f4a4a7a74714a250000302e0b00353e2b05353520,
   0x1f2a1f1f2f11244a4f4a4a7a74710000302e0b002520353e2b053535,
   0x241f2a1f1f2f11714a4f4a4a7a7400302e0b0025003520353e2b0535,
   0x11241f2a1f1f2f74714a4f4a4a7a302e0b00250000353520353e2b05,
   0x153b2e253025252e0b00250000304a44417a7f7a7a0f3f3f0a3f0431,
   0x25153b2e2530250b00250000302e7a4a44417a7f7a310f3f3f0a3f04,
   0x2525153b2e253000250000302e0b7a7a4a44417a7f04310f3f3f0a3f,
   0x302525153b2e25250000302e0b007f7a7a4a44417a3f04310f3f3f0a,
   0x25302525153b2e0000302e0b00257a7f7a7a4a44410a3f04310f3f3f,
   0x2e25302525153b00302e0b002500417a7f7a7a4a443f0a3f04310f3f,
   0x3b2e2530252515302e0b0025000044417a7f7a7a4a3f3f0a3f04310f,
   0x0e2b2005202010052b3e352035353f01340f3a0f0f4a7a7a7f7a4144,
   0x2b20052020100e35052b3e3520350f3f01340f3a0f444a7a7a7f7a41,
   0x20052020100e2b3535052b3e35200f0f3f01340f3a41444a7a7a7f7a,
   0x052020100e2b20203535052b3e353a0f0f3f01340f7a41444a7a7a7f,
   0x2020100e2b200535203535052b3e0f3a0f0f3f01347f7a41444a7a7a,
   0x20100e2b2005203e35203535052b340f3a0f0f3f017a7f7a41444a7a,
   0x100e2b200520202b3e352035350501340f3a0f0f3f7a7a7f7a41444a]

end ArrayData

/-- Map even labels 1–4 to 0,2,1,3 and odd labels 1–4 to 2,0,1,3. -/
def table5 : Table 20 := ArrayData.unpack ArrayData.raw20

/-- Map even labels 1–4 to 0,2,3,1 and odd labels 1–4 to 2,3,0,1. -/
def table7 : Table 28 := ArrayData.unpack ArrayData.raw28

set_option maxHeartbeats 50000000 in
theorem cert5 : Certified table5 5 := by
  apply Packed.certify (by decide)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 50000000 in
theorem cert7 : Certified table7 7 := by
  apply Packed.certify (by decide)
  · decide +kernel
  · decide +kernel

end TwoPair
