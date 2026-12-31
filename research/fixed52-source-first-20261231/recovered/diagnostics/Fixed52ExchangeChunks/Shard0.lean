import diagnostics.Fixed52ExchangeChunks.T005
import diagnostics.Fixed52ExchangeChunks.T006
import diagnostics.Fixed52ExchangeChunks.T008
import diagnostics.Fixed52ExchangeChunks.T016
import diagnostics.Fixed52ExchangeChunks.T032
import diagnostics.Fixed52ExchangeChunks.T037
import diagnostics.Fixed52ExchangeChunks.T038
import diagnostics.Fixed52ExchangeChunks.T041
import diagnostics.Fixed52ExchangeChunks.T050
import diagnostics.Fixed52ExchangeChunks.T064
import diagnostics.Fixed52ExchangeChunks.T068
import diagnostics.Fixed52ExchangeChunks.T076
import diagnostics.Fixed52ExchangeChunks.T097
import diagnostics.Fixed52ExchangeChunks.T101
import diagnostics.Fixed52ExchangeChunks.T104
import diagnostics.Fixed52ExchangeChunks.T108
import diagnostics.Fixed52ExchangeChunks.T117
import diagnostics.Fixed52ExchangeChunks.T128
import diagnostics.Fixed52ExchangeChunks.T132
import diagnostics.Fixed52ExchangeChunks.T148
import diagnostics.Fixed52ExchangeChunks.T162
import diagnostics.Fixed52ExchangeChunks.T166
import diagnostics.Fixed52ExchangeChunks.T174
import diagnostics.Fixed52ExchangeChunks.T176
import diagnostics.Fixed52ExchangeChunks.T180
import diagnostics.Fixed52ExchangeChunks.T196
import diagnostics.Fixed52ExchangeChunks.T200
import diagnostics.Fixed52ExchangeChunks.T208
import diagnostics.Fixed52ExchangeChunks.T224
import diagnostics.Fixed52ExchangeChunks.T228
import diagnostics.Fixed52ExchangeChunks.T232
import diagnostics.Fixed52ExchangeChunks.T240

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ExchangeChunks.Shard0
open OAI.BFSSQuantum FCP.BFSSFixed52

private theorem invariant_append (bs cs : List (Fin 256))
    (hb : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords bs) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords bs))
    (hc : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords cs) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords cs)) :
    ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords (bs ++ cs)) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords (bs ++ cs)) := by
  intro m
  unfold exchangeGroupRecords at *
  rw [List.flatMap_append, recordSum_append_color, recordSum_append_color, hb m, hc m, mul_add]

private theorem orbit0 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [41, 50]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [41, 50]) := by
  intro m
  have hp : exchangeGroupRecords [41, 50] = colorSourceBlock 41 ++ colorSourceBlock 50 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T050.block_transport, FCP.BFSSFixed52ExchangeChunks.T041.block_transport]
  ring

private theorem orbit1 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [101, 166]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [101, 166]) := by
  intro m
  have hp : exchangeGroupRecords [101, 166] = colorSourceBlock 101 ++ colorSourceBlock 166 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T166.block_transport, FCP.BFSSFixed52ExchangeChunks.T101.block_transport]
  ring

private theorem orbit2 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [37, 38]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [37, 38]) := by
  intro m
  have hp : exchangeGroupRecords [37, 38] = colorSourceBlock 37 ++ colorSourceBlock 38 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T038.block_transport, FCP.BFSSFixed52ExchangeChunks.T037.block_transport]
  ring

private theorem orbit3 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [117, 174]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [117, 174]) := by
  intro m
  have hp : exchangeGroupRecords [117, 174] = colorSourceBlock 117 ++ colorSourceBlock 174 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T174.block_transport, FCP.BFSSFixed52ExchangeChunks.T117.block_transport]
  ring

private theorem orbit4 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [76, 148]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [76, 148]) := by
  intro m
  have hp : exchangeGroupRecords [76, 148] = colorSourceBlock 76 ++ colorSourceBlock 148 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T148.block_transport, FCP.BFSSFixed52ExchangeChunks.T076.block_transport]
  ring

private theorem orbit5 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [104, 176]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [104, 176]) := by
  intro m
  have hp : exchangeGroupRecords [104, 176] = colorSourceBlock 104 ++ colorSourceBlock 176 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T176.block_transport, FCP.BFSSFixed52ExchangeChunks.T104.block_transport]
  ring

private theorem orbit6 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [108, 180]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [108, 180]) := by
  intro m
  have hp : exchangeGroupRecords [108, 180] = colorSourceBlock 108 ++ colorSourceBlock 180 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T180.block_transport, FCP.BFSSFixed52ExchangeChunks.T108.block_transport]
  ring

private theorem orbit7 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [68, 132]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [68, 132]) := by
  intro m
  have hp : exchangeGroupRecords [68, 132] = colorSourceBlock 68 ++ colorSourceBlock 132 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T132.block_transport, FCP.BFSSFixed52ExchangeChunks.T068.block_transport]
  ring

private theorem orbit8 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [200, 208]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [200, 208]) := by
  intro m
  have hp : exchangeGroupRecords [200, 208] = colorSourceBlock 200 ++ colorSourceBlock 208 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T208.block_transport, FCP.BFSSFixed52ExchangeChunks.T200.block_transport]
  ring

private theorem orbit9 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [97, 162]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [97, 162]) := by
  intro m
  have hp : exchangeGroupRecords [97, 162] = colorSourceBlock 97 ++ colorSourceBlock 162 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T162.block_transport, FCP.BFSSFixed52ExchangeChunks.T097.block_transport]
  ring

private theorem orbit10 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [5, 6]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [5, 6]) := by
  intro m
  have hp : exchangeGroupRecords [5, 6] = colorSourceBlock 5 ++ colorSourceBlock 6 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T006.block_transport, FCP.BFSSFixed52ExchangeChunks.T005.block_transport]
  ring

private theorem orbit11 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [8, 16]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [8, 16]) := by
  intro m
  have hp : exchangeGroupRecords [8, 16] = colorSourceBlock 8 ++ colorSourceBlock 16 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T016.block_transport, FCP.BFSSFixed52ExchangeChunks.T008.block_transport]
  ring

private theorem orbit12 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [64, 128]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [64, 128]) := by
  intro m
  have hp : exchangeGroupRecords [64, 128] = colorSourceBlock 64 ++ colorSourceBlock 128 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T128.block_transport, FCP.BFSSFixed52ExchangeChunks.T064.block_transport]
  ring

private theorem orbit13 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [232, 240]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [232, 240]) := by
  intro m
  have hp : exchangeGroupRecords [232, 240] = colorSourceBlock 232 ++ colorSourceBlock 240 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T240.block_transport, FCP.BFSSFixed52ExchangeChunks.T232.block_transport]
  ring

private theorem orbit14 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [196]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [196]) := by
  intro m
  have hp : exchangeGroupRecords [196] = colorSourceBlock 196 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T196.block_transport m

private theorem orbit15 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [32]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [32]) := by
  intro m
  have hp : exchangeGroupRecords [32] = colorSourceBlock 32 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T032.block_transport m

private theorem orbit16 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [228]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [228]) := by
  intro m
  have hp : exchangeGroupRecords [228] = colorSourceBlock 228 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T228.block_transport m

private theorem orbit17 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [224]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [224]) := by
  intro m
  have hp : exchangeGroupRecords [224] = colorSourceBlock 224 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T224.block_transport m

def blocks : List (Fin 256) := [41, 50, 101, 166, 37, 38, 117, 174, 76, 148, 104, 176, 108, 180, 68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224]

private def ExchangeInvariant (bs : List (Fin 256)) : Prop :=
  ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords bs) =
    exchangeSign m * recordSum m.val (exchangeGroupRecords bs)

private theorem invariant_append_named (bs cs : List (Fin 256))
    (hb : ExchangeInvariant bs) (hc : ExchangeInvariant cs) :
    ExchangeInvariant (bs ++ cs) := by
  unfold ExchangeInvariant at *
  exact invariant_append bs cs hb hc

private theorem namedOrbit0 : ExchangeInvariant [41, 50] := orbit0

private theorem namedOrbit1 : ExchangeInvariant [101, 166] := orbit1

private theorem namedOrbit2 : ExchangeInvariant [37, 38] := orbit2

private theorem namedOrbit3 : ExchangeInvariant [117, 174] := orbit3

private theorem namedOrbit4 : ExchangeInvariant [76, 148] := orbit4

private theorem namedOrbit5 : ExchangeInvariant [104, 176] := orbit5

private theorem namedOrbit6 : ExchangeInvariant [108, 180] := orbit6

private theorem namedOrbit7 : ExchangeInvariant [68, 132] := orbit7

private theorem namedOrbit8 : ExchangeInvariant [200, 208] := orbit8

private theorem namedOrbit9 : ExchangeInvariant [97, 162] := orbit9

private theorem namedOrbit10 : ExchangeInvariant [5, 6] := orbit10

private theorem namedOrbit11 : ExchangeInvariant [8, 16] := orbit11

private theorem namedOrbit12 : ExchangeInvariant [64, 128] := orbit12

private theorem namedOrbit13 : ExchangeInvariant [232, 240] := orbit13

private theorem namedOrbit14 : ExchangeInvariant [196] := orbit14

private theorem namedOrbit15 : ExchangeInvariant [32] := orbit15

private theorem namedOrbit16 : ExchangeInvariant [228] := orbit16

private theorem namedOrbit17 : ExchangeInvariant [224] := orbit17

section
attribute [local irreducible] ExchangeInvariant

private theorem suffix17 : ExchangeInvariant [224] := namedOrbit17

private theorem suffix16 : ExchangeInvariant [228, 224] := by
  exact invariant_append_named [228] [224] namedOrbit16 suffix17

private theorem suffix15 : ExchangeInvariant [32, 228, 224] := by
  exact invariant_append_named [32] [228, 224] namedOrbit15 suffix16

private theorem suffix14 : ExchangeInvariant [196, 32, 228, 224] := by
  exact invariant_append_named [196] [32, 228, 224] namedOrbit14 suffix15

private theorem suffix13 : ExchangeInvariant [232, 240, 196, 32, 228, 224] := by
  exact invariant_append_named [232, 240] [196, 32, 228, 224] namedOrbit13 suffix14

private theorem suffix12 : ExchangeInvariant [64, 128, 232, 240, 196, 32, 228, 224] := by
  exact invariant_append_named [64, 128] [232, 240, 196, 32, 228, 224] namedOrbit12 suffix13

private theorem suffix11 : ExchangeInvariant [8, 16, 64, 128, 232, 240, 196, 32, 228, 224] := by
  exact invariant_append_named [8, 16] [64, 128, 232, 240, 196, 32, 228, 224] namedOrbit11 suffix12

private theorem suffix10 : ExchangeInvariant [5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] := by
  exact invariant_append_named [5, 6] [8, 16, 64, 128, 232, 240, 196, 32, 228, 224] namedOrbit10 suffix11

private theorem suffix9 : ExchangeInvariant [97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] := by
  exact invariant_append_named [97, 162] [5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] namedOrbit9 suffix10

private theorem suffix8 : ExchangeInvariant [200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] := by
  exact invariant_append_named [200, 208] [97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] namedOrbit8 suffix9

private theorem suffix7 : ExchangeInvariant [68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] := by
  exact invariant_append_named [68, 132] [200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] namedOrbit7 suffix8

private theorem suffix6 : ExchangeInvariant [108, 180, 68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] := by
  exact invariant_append_named [108, 180] [68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] namedOrbit6 suffix7

private theorem suffix5 : ExchangeInvariant [104, 176, 108, 180, 68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] := by
  exact invariant_append_named [104, 176] [108, 180, 68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] namedOrbit5 suffix6

private theorem suffix4 : ExchangeInvariant [76, 148, 104, 176, 108, 180, 68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] := by
  exact invariant_append_named [76, 148] [104, 176, 108, 180, 68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] namedOrbit4 suffix5

private theorem suffix3 : ExchangeInvariant [117, 174, 76, 148, 104, 176, 108, 180, 68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] := by
  exact invariant_append_named [117, 174] [76, 148, 104, 176, 108, 180, 68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] namedOrbit3 suffix4

private theorem suffix2 : ExchangeInvariant [37, 38, 117, 174, 76, 148, 104, 176, 108, 180, 68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] := by
  exact invariant_append_named [37, 38] [117, 174, 76, 148, 104, 176, 108, 180, 68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] namedOrbit2 suffix3

private theorem suffix1 : ExchangeInvariant [101, 166, 37, 38, 117, 174, 76, 148, 104, 176, 108, 180, 68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] := by
  exact invariant_append_named [101, 166] [37, 38, 117, 174, 76, 148, 104, 176, 108, 180, 68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] namedOrbit1 suffix2

private theorem suffix0 : ExchangeInvariant [41, 50, 101, 166, 37, 38, 117, 174, 76, 148, 104, 176, 108, 180, 68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] := by
  exact invariant_append_named [41, 50] [101, 166, 37, 38, 117, 174, 76, 148, 104, 176, 108, 180, 68, 132, 200, 208, 97, 162, 5, 6, 8, 16, 64, 128, 232, 240, 196, 32, 228, 224] namedOrbit0 suffix1

private theorem assembled : ExchangeInvariant blocks := suffix0

end

theorem shard_exchange : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords blocks) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords blocks) := assembled

#print axioms shard_exchange

end FCP.BFSSFixed52ExchangeChunks.Shard0
