import diagnostics.Fixed52ExchangeChunks.T011
import diagnostics.Fixed52ExchangeChunks.T019
import diagnostics.Fixed52ExchangeChunks.T025
import diagnostics.Fixed52ExchangeChunks.T026
import diagnostics.Fixed52ExchangeChunks.T035
import diagnostics.Fixed52ExchangeChunks.T042
import diagnostics.Fixed52ExchangeChunks.T049
import diagnostics.Fixed52ExchangeChunks.T057
import diagnostics.Fixed52ExchangeChunks.T058
import diagnostics.Fixed52ExchangeChunks.T067
import diagnostics.Fixed52ExchangeChunks.T071
import diagnostics.Fixed52ExchangeChunks.T079
import diagnostics.Fixed52ExchangeChunks.T098
import diagnostics.Fixed52ExchangeChunks.T102
import diagnostics.Fixed52ExchangeChunks.T107
import diagnostics.Fixed52ExchangeChunks.T111
import diagnostics.Fixed52ExchangeChunks.T118
import diagnostics.Fixed52ExchangeChunks.T131
import diagnostics.Fixed52ExchangeChunks.T135
import diagnostics.Fixed52ExchangeChunks.T151
import diagnostics.Fixed52ExchangeChunks.T161
import diagnostics.Fixed52ExchangeChunks.T165
import diagnostics.Fixed52ExchangeChunks.T173
import diagnostics.Fixed52ExchangeChunks.T179
import diagnostics.Fixed52ExchangeChunks.T183
import diagnostics.Fixed52ExchangeChunks.T199
import diagnostics.Fixed52ExchangeChunks.T203
import diagnostics.Fixed52ExchangeChunks.T211
import diagnostics.Fixed52ExchangeChunks.T227
import diagnostics.Fixed52ExchangeChunks.T231
import diagnostics.Fixed52ExchangeChunks.T235
import diagnostics.Fixed52ExchangeChunks.T243

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ExchangeChunks.Shard1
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

private theorem orbit0 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [42, 49]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [42, 49]) := by
  intro m
  have hp : exchangeGroupRecords [42, 49] = colorSourceBlock 42 ++ colorSourceBlock 49 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T049.block_transport, FCP.BFSSFixed52ExchangeChunks.T042.block_transport]
  ring

private theorem orbit1 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [102, 165]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [102, 165]) := by
  intro m
  have hp : exchangeGroupRecords [102, 165] = colorSourceBlock 102 ++ colorSourceBlock 165 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T165.block_transport, FCP.BFSSFixed52ExchangeChunks.T102.block_transport]
  ring

private theorem orbit2 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [57, 58]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [57, 58]) := by
  intro m
  have hp : exchangeGroupRecords [57, 58] = colorSourceBlock 57 ++ colorSourceBlock 58 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T058.block_transport, FCP.BFSSFixed52ExchangeChunks.T057.block_transport]
  ring

private theorem orbit3 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [118, 173]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [118, 173]) := by
  intro m
  have hp : exchangeGroupRecords [118, 173] = colorSourceBlock 118 ++ colorSourceBlock 173 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T173.block_transport, FCP.BFSSFixed52ExchangeChunks.T118.block_transport]
  ring

private theorem orbit4 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [79, 151]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [79, 151]) := by
  intro m
  have hp : exchangeGroupRecords [79, 151] = colorSourceBlock 79 ++ colorSourceBlock 151 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T151.block_transport, FCP.BFSSFixed52ExchangeChunks.T079.block_transport]
  ring

private theorem orbit5 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [107, 179]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [107, 179]) := by
  intro m
  have hp : exchangeGroupRecords [107, 179] = colorSourceBlock 107 ++ colorSourceBlock 179 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T179.block_transport, FCP.BFSSFixed52ExchangeChunks.T107.block_transport]
  ring

private theorem orbit6 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [111, 183]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [111, 183]) := by
  intro m
  have hp : exchangeGroupRecords [111, 183] = colorSourceBlock 111 ++ colorSourceBlock 183 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T183.block_transport, FCP.BFSSFixed52ExchangeChunks.T111.block_transport]
  ring

private theorem orbit7 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [71, 135]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [71, 135]) := by
  intro m
  have hp : exchangeGroupRecords [71, 135] = colorSourceBlock 71 ++ colorSourceBlock 135 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T135.block_transport, FCP.BFSSFixed52ExchangeChunks.T071.block_transport]
  ring

private theorem orbit8 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [203, 211]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [203, 211]) := by
  intro m
  have hp : exchangeGroupRecords [203, 211] = colorSourceBlock 203 ++ colorSourceBlock 211 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T211.block_transport, FCP.BFSSFixed52ExchangeChunks.T203.block_transport]
  ring

private theorem orbit9 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [98, 161]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [98, 161]) := by
  intro m
  have hp : exchangeGroupRecords [98, 161] = colorSourceBlock 98 ++ colorSourceBlock 161 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T161.block_transport, FCP.BFSSFixed52ExchangeChunks.T098.block_transport]
  ring

private theorem orbit10 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [25, 26]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [25, 26]) := by
  intro m
  have hp : exchangeGroupRecords [25, 26] = colorSourceBlock 25 ++ colorSourceBlock 26 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T026.block_transport, FCP.BFSSFixed52ExchangeChunks.T025.block_transport]
  ring

private theorem orbit11 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [11, 19]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [11, 19]) := by
  intro m
  have hp : exchangeGroupRecords [11, 19] = colorSourceBlock 11 ++ colorSourceBlock 19 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T019.block_transport, FCP.BFSSFixed52ExchangeChunks.T011.block_transport]
  ring

private theorem orbit12 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [67, 131]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [67, 131]) := by
  intro m
  have hp : exchangeGroupRecords [67, 131] = colorSourceBlock 67 ++ colorSourceBlock 131 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T131.block_transport, FCP.BFSSFixed52ExchangeChunks.T067.block_transport]
  ring

private theorem orbit13 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [235, 243]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [235, 243]) := by
  intro m
  have hp : exchangeGroupRecords [235, 243] = colorSourceBlock 235 ++ colorSourceBlock 243 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T243.block_transport, FCP.BFSSFixed52ExchangeChunks.T235.block_transport]
  ring

private theorem orbit14 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [199]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [199]) := by
  intro m
  have hp : exchangeGroupRecords [199] = colorSourceBlock 199 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T199.block_transport m

private theorem orbit15 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [35]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [35]) := by
  intro m
  have hp : exchangeGroupRecords [35] = colorSourceBlock 35 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T035.block_transport m

private theorem orbit16 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [231]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [231]) := by
  intro m
  have hp : exchangeGroupRecords [231] = colorSourceBlock 231 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T231.block_transport m

private theorem orbit17 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [227]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [227]) := by
  intro m
  have hp : exchangeGroupRecords [227] = colorSourceBlock 227 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T227.block_transport m

def blocks : List (Fin 256) := [42, 49, 102, 165, 57, 58, 118, 173, 79, 151, 107, 179, 111, 183, 71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227]

private def ExchangeInvariant (bs : List (Fin 256)) : Prop :=
  ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords bs) =
    exchangeSign m * recordSum m.val (exchangeGroupRecords bs)

private theorem invariant_append_named (bs cs : List (Fin 256))
    (hb : ExchangeInvariant bs) (hc : ExchangeInvariant cs) :
    ExchangeInvariant (bs ++ cs) := by
  unfold ExchangeInvariant at *
  exact invariant_append bs cs hb hc

private theorem namedOrbit0 : ExchangeInvariant [42, 49] := orbit0

private theorem namedOrbit1 : ExchangeInvariant [102, 165] := orbit1

private theorem namedOrbit2 : ExchangeInvariant [57, 58] := orbit2

private theorem namedOrbit3 : ExchangeInvariant [118, 173] := orbit3

private theorem namedOrbit4 : ExchangeInvariant [79, 151] := orbit4

private theorem namedOrbit5 : ExchangeInvariant [107, 179] := orbit5

private theorem namedOrbit6 : ExchangeInvariant [111, 183] := orbit6

private theorem namedOrbit7 : ExchangeInvariant [71, 135] := orbit7

private theorem namedOrbit8 : ExchangeInvariant [203, 211] := orbit8

private theorem namedOrbit9 : ExchangeInvariant [98, 161] := orbit9

private theorem namedOrbit10 : ExchangeInvariant [25, 26] := orbit10

private theorem namedOrbit11 : ExchangeInvariant [11, 19] := orbit11

private theorem namedOrbit12 : ExchangeInvariant [67, 131] := orbit12

private theorem namedOrbit13 : ExchangeInvariant [235, 243] := orbit13

private theorem namedOrbit14 : ExchangeInvariant [199] := orbit14

private theorem namedOrbit15 : ExchangeInvariant [35] := orbit15

private theorem namedOrbit16 : ExchangeInvariant [231] := orbit16

private theorem namedOrbit17 : ExchangeInvariant [227] := orbit17

section
attribute [local irreducible] ExchangeInvariant

private theorem suffix17 : ExchangeInvariant [227] := namedOrbit17

private theorem suffix16 : ExchangeInvariant [231, 227] := by
  exact invariant_append_named [231] [227] namedOrbit16 suffix17

private theorem suffix15 : ExchangeInvariant [35, 231, 227] := by
  exact invariant_append_named [35] [231, 227] namedOrbit15 suffix16

private theorem suffix14 : ExchangeInvariant [199, 35, 231, 227] := by
  exact invariant_append_named [199] [35, 231, 227] namedOrbit14 suffix15

private theorem suffix13 : ExchangeInvariant [235, 243, 199, 35, 231, 227] := by
  exact invariant_append_named [235, 243] [199, 35, 231, 227] namedOrbit13 suffix14

private theorem suffix12 : ExchangeInvariant [67, 131, 235, 243, 199, 35, 231, 227] := by
  exact invariant_append_named [67, 131] [235, 243, 199, 35, 231, 227] namedOrbit12 suffix13

private theorem suffix11 : ExchangeInvariant [11, 19, 67, 131, 235, 243, 199, 35, 231, 227] := by
  exact invariant_append_named [11, 19] [67, 131, 235, 243, 199, 35, 231, 227] namedOrbit11 suffix12

private theorem suffix10 : ExchangeInvariant [25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] := by
  exact invariant_append_named [25, 26] [11, 19, 67, 131, 235, 243, 199, 35, 231, 227] namedOrbit10 suffix11

private theorem suffix9 : ExchangeInvariant [98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] := by
  exact invariant_append_named [98, 161] [25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] namedOrbit9 suffix10

private theorem suffix8 : ExchangeInvariant [203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] := by
  exact invariant_append_named [203, 211] [98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] namedOrbit8 suffix9

private theorem suffix7 : ExchangeInvariant [71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] := by
  exact invariant_append_named [71, 135] [203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] namedOrbit7 suffix8

private theorem suffix6 : ExchangeInvariant [111, 183, 71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] := by
  exact invariant_append_named [111, 183] [71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] namedOrbit6 suffix7

private theorem suffix5 : ExchangeInvariant [107, 179, 111, 183, 71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] := by
  exact invariant_append_named [107, 179] [111, 183, 71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] namedOrbit5 suffix6

private theorem suffix4 : ExchangeInvariant [79, 151, 107, 179, 111, 183, 71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] := by
  exact invariant_append_named [79, 151] [107, 179, 111, 183, 71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] namedOrbit4 suffix5

private theorem suffix3 : ExchangeInvariant [118, 173, 79, 151, 107, 179, 111, 183, 71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] := by
  exact invariant_append_named [118, 173] [79, 151, 107, 179, 111, 183, 71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] namedOrbit3 suffix4

private theorem suffix2 : ExchangeInvariant [57, 58, 118, 173, 79, 151, 107, 179, 111, 183, 71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] := by
  exact invariant_append_named [57, 58] [118, 173, 79, 151, 107, 179, 111, 183, 71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] namedOrbit2 suffix3

private theorem suffix1 : ExchangeInvariant [102, 165, 57, 58, 118, 173, 79, 151, 107, 179, 111, 183, 71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] := by
  exact invariant_append_named [102, 165] [57, 58, 118, 173, 79, 151, 107, 179, 111, 183, 71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] namedOrbit1 suffix2

private theorem suffix0 : ExchangeInvariant [42, 49, 102, 165, 57, 58, 118, 173, 79, 151, 107, 179, 111, 183, 71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] := by
  exact invariant_append_named [42, 49] [102, 165, 57, 58, 118, 173, 79, 151, 107, 179, 111, 183, 71, 135, 203, 211, 98, 161, 25, 26, 11, 19, 67, 131, 235, 243, 199, 35, 231, 227] namedOrbit0 suffix1

private theorem assembled : ExchangeInvariant blocks := suffix0

end

theorem shard_exchange : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords blocks) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords blocks) := assembled

#print axioms shard_exchange

end FCP.BFSSFixed52ExchangeChunks.Shard1
