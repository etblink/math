import diagnostics.Fixed52ExchangeChunks.T000
import diagnostics.Fixed52ExchangeChunks.T001
import diagnostics.Fixed52ExchangeChunks.T002
import diagnostics.Fixed52ExchangeChunks.T004
import diagnostics.Fixed52ExchangeChunks.T009
import diagnostics.Fixed52ExchangeChunks.T018
import diagnostics.Fixed52ExchangeChunks.T036
import diagnostics.Fixed52ExchangeChunks.T040
import diagnostics.Fixed52ExchangeChunks.T048
import diagnostics.Fixed52ExchangeChunks.T065
import diagnostics.Fixed52ExchangeChunks.T069
import diagnostics.Fixed52ExchangeChunks.T072
import diagnostics.Fixed52ExchangeChunks.T073
import diagnostics.Fixed52ExchangeChunks.T081
import diagnostics.Fixed52ExchangeChunks.T096
import diagnostics.Fixed52ExchangeChunks.T100
import diagnostics.Fixed52ExchangeChunks.T109
import diagnostics.Fixed52ExchangeChunks.T130
import diagnostics.Fixed52ExchangeChunks.T134
import diagnostics.Fixed52ExchangeChunks.T138
import diagnostics.Fixed52ExchangeChunks.T144
import diagnostics.Fixed52ExchangeChunks.T146
import diagnostics.Fixed52ExchangeChunks.T160
import diagnostics.Fixed52ExchangeChunks.T164
import diagnostics.Fixed52ExchangeChunks.T182
import diagnostics.Fixed52ExchangeChunks.T192
import diagnostics.Fixed52ExchangeChunks.T193
import diagnostics.Fixed52ExchangeChunks.T194
import diagnostics.Fixed52ExchangeChunks.T201
import diagnostics.Fixed52ExchangeChunks.T210
import diagnostics.Fixed52ExchangeChunks.T233
import diagnostics.Fixed52ExchangeChunks.T242

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ExchangeChunks.Shard4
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

private theorem orbit0 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [69, 134]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [69, 134]) := by
  intro m
  have hp : exchangeGroupRecords [69, 134] = colorSourceBlock 69 ++ colorSourceBlock 134 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T134.block_transport, FCP.BFSSFixed52ExchangeChunks.T069.block_transport]
  ring

private theorem orbit1 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [201, 210]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [201, 210]) := by
  intro m
  have hp : exchangeGroupRecords [201, 210] = colorSourceBlock 201 ++ colorSourceBlock 210 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T210.block_transport, FCP.BFSSFixed52ExchangeChunks.T201.block_transport]
  ring

private theorem orbit2 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [81, 138]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [81, 138]) := by
  intro m
  have hp : exchangeGroupRecords [81, 138] = colorSourceBlock 81 ++ colorSourceBlock 138 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T138.block_transport, FCP.BFSSFixed52ExchangeChunks.T081.block_transport]
  ring

private theorem orbit3 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [73, 146]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [73, 146]) := by
  intro m
  have hp : exchangeGroupRecords [73, 146] = colorSourceBlock 73 ++ colorSourceBlock 146 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T146.block_transport, FCP.BFSSFixed52ExchangeChunks.T073.block_transport]
  ring

private theorem orbit4 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [109, 182]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [109, 182]) := by
  intro m
  have hp : exchangeGroupRecords [109, 182] = colorSourceBlock 109 ++ colorSourceBlock 182 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T182.block_transport, FCP.BFSSFixed52ExchangeChunks.T109.block_transport]
  ring

private theorem orbit5 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [72, 144]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [72, 144]) := by
  intro m
  have hp : exchangeGroupRecords [72, 144] = colorSourceBlock 72 ++ colorSourceBlock 144 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T144.block_transport, FCP.BFSSFixed52ExchangeChunks.T072.block_transport]
  ring

private theorem orbit6 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [40, 48]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [40, 48]) := by
  intro m
  have hp : exchangeGroupRecords [40, 48] = colorSourceBlock 40 ++ colorSourceBlock 48 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T048.block_transport, FCP.BFSSFixed52ExchangeChunks.T040.block_transport]
  ring

private theorem orbit7 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [100, 164]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [100, 164]) := by
  intro m
  have hp : exchangeGroupRecords [100, 164] = colorSourceBlock 100 ++ colorSourceBlock 164 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T164.block_transport, FCP.BFSSFixed52ExchangeChunks.T100.block_transport]
  ring

private theorem orbit8 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [9, 18]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [9, 18]) := by
  intro m
  have hp : exchangeGroupRecords [9, 18] = colorSourceBlock 9 ++ colorSourceBlock 18 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T018.block_transport, FCP.BFSSFixed52ExchangeChunks.T009.block_transport]
  ring

private theorem orbit9 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [65, 130]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [65, 130]) := by
  intro m
  have hp : exchangeGroupRecords [65, 130] = colorSourceBlock 65 ++ colorSourceBlock 130 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T130.block_transport, FCP.BFSSFixed52ExchangeChunks.T065.block_transport]
  ring

private theorem orbit10 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [233, 242]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [233, 242]) := by
  intro m
  have hp : exchangeGroupRecords [233, 242] = colorSourceBlock 233 ++ colorSourceBlock 242 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T242.block_transport, FCP.BFSSFixed52ExchangeChunks.T233.block_transport]
  ring

private theorem orbit11 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [193, 194]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [193, 194]) := by
  intro m
  have hp : exchangeGroupRecords [193, 194] = colorSourceBlock 193 ++ colorSourceBlock 194 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T194.block_transport, FCP.BFSSFixed52ExchangeChunks.T193.block_transport]
  ring

private theorem orbit12 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [96, 160]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [96, 160]) := by
  intro m
  have hp : exchangeGroupRecords [96, 160] = colorSourceBlock 96 ++ colorSourceBlock 160 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T160.block_transport, FCP.BFSSFixed52ExchangeChunks.T096.block_transport]
  ring

private theorem orbit13 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [1, 2]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [1, 2]) := by
  intro m
  have hp : exchangeGroupRecords [1, 2] = colorSourceBlock 1 ++ colorSourceBlock 2 := by
    simp [exchangeGroupRecords]
  rw [hp, recordSum_append_color, recordSum_append_color,
    FCP.BFSSFixed52ExchangeChunks.T002.block_transport, FCP.BFSSFixed52ExchangeChunks.T001.block_transport]
  ring

private theorem orbit14 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [36]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [36]) := by
  intro m
  have hp : exchangeGroupRecords [36] = colorSourceBlock 36 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T036.block_transport m

private theorem orbit15 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [4]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [4]) := by
  intro m
  have hp : exchangeGroupRecords [4] = colorSourceBlock 4 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T004.block_transport m

private theorem orbit16 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [192]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [192]) := by
  intro m
  have hp : exchangeGroupRecords [192] = colorSourceBlock 192 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T192.block_transport m

private theorem orbit17 : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords [0]) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords [0]) := by
  intro m
  have hp : exchangeGroupRecords [0] = colorSourceBlock 0 := by
    simp [exchangeGroupRecords]
  rw [hp]
  exact FCP.BFSSFixed52ExchangeChunks.T000.block_transport m

def blocks : List (Fin 256) := [69, 134, 201, 210, 81, 138, 73, 146, 109, 182, 72, 144, 40, 48, 100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0]

private def ExchangeInvariant (bs : List (Fin 256)) : Prop :=
  ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords bs) =
    exchangeSign m * recordSum m.val (exchangeGroupRecords bs)

private theorem invariant_append_named (bs cs : List (Fin 256))
    (hb : ExchangeInvariant bs) (hc : ExchangeInvariant cs) :
    ExchangeInvariant (bs ++ cs) := by
  unfold ExchangeInvariant at *
  exact invariant_append bs cs hb hc

private theorem namedOrbit0 : ExchangeInvariant [69, 134] := orbit0

private theorem namedOrbit1 : ExchangeInvariant [201, 210] := orbit1

private theorem namedOrbit2 : ExchangeInvariant [81, 138] := orbit2

private theorem namedOrbit3 : ExchangeInvariant [73, 146] := orbit3

private theorem namedOrbit4 : ExchangeInvariant [109, 182] := orbit4

private theorem namedOrbit5 : ExchangeInvariant [72, 144] := orbit5

private theorem namedOrbit6 : ExchangeInvariant [40, 48] := orbit6

private theorem namedOrbit7 : ExchangeInvariant [100, 164] := orbit7

private theorem namedOrbit8 : ExchangeInvariant [9, 18] := orbit8

private theorem namedOrbit9 : ExchangeInvariant [65, 130] := orbit9

private theorem namedOrbit10 : ExchangeInvariant [233, 242] := orbit10

private theorem namedOrbit11 : ExchangeInvariant [193, 194] := orbit11

private theorem namedOrbit12 : ExchangeInvariant [96, 160] := orbit12

private theorem namedOrbit13 : ExchangeInvariant [1, 2] := orbit13

private theorem namedOrbit14 : ExchangeInvariant [36] := orbit14

private theorem namedOrbit15 : ExchangeInvariant [4] := orbit15

private theorem namedOrbit16 : ExchangeInvariant [192] := orbit16

private theorem namedOrbit17 : ExchangeInvariant [0] := orbit17

section
attribute [local irreducible] ExchangeInvariant

private theorem suffix17 : ExchangeInvariant [0] := namedOrbit17

private theorem suffix16 : ExchangeInvariant [192, 0] := by
  exact invariant_append_named [192] [0] namedOrbit16 suffix17

private theorem suffix15 : ExchangeInvariant [4, 192, 0] := by
  exact invariant_append_named [4] [192, 0] namedOrbit15 suffix16

private theorem suffix14 : ExchangeInvariant [36, 4, 192, 0] := by
  exact invariant_append_named [36] [4, 192, 0] namedOrbit14 suffix15

private theorem suffix13 : ExchangeInvariant [1, 2, 36, 4, 192, 0] := by
  exact invariant_append_named [1, 2] [36, 4, 192, 0] namedOrbit13 suffix14

private theorem suffix12 : ExchangeInvariant [96, 160, 1, 2, 36, 4, 192, 0] := by
  exact invariant_append_named [96, 160] [1, 2, 36, 4, 192, 0] namedOrbit12 suffix13

private theorem suffix11 : ExchangeInvariant [193, 194, 96, 160, 1, 2, 36, 4, 192, 0] := by
  exact invariant_append_named [193, 194] [96, 160, 1, 2, 36, 4, 192, 0] namedOrbit11 suffix12

private theorem suffix10 : ExchangeInvariant [233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] := by
  exact invariant_append_named [233, 242] [193, 194, 96, 160, 1, 2, 36, 4, 192, 0] namedOrbit10 suffix11

private theorem suffix9 : ExchangeInvariant [65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] := by
  exact invariant_append_named [65, 130] [233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] namedOrbit9 suffix10

private theorem suffix8 : ExchangeInvariant [9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] := by
  exact invariant_append_named [9, 18] [65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] namedOrbit8 suffix9

private theorem suffix7 : ExchangeInvariant [100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] := by
  exact invariant_append_named [100, 164] [9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] namedOrbit7 suffix8

private theorem suffix6 : ExchangeInvariant [40, 48, 100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] := by
  exact invariant_append_named [40, 48] [100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] namedOrbit6 suffix7

private theorem suffix5 : ExchangeInvariant [72, 144, 40, 48, 100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] := by
  exact invariant_append_named [72, 144] [40, 48, 100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] namedOrbit5 suffix6

private theorem suffix4 : ExchangeInvariant [109, 182, 72, 144, 40, 48, 100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] := by
  exact invariant_append_named [109, 182] [72, 144, 40, 48, 100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] namedOrbit4 suffix5

private theorem suffix3 : ExchangeInvariant [73, 146, 109, 182, 72, 144, 40, 48, 100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] := by
  exact invariant_append_named [73, 146] [109, 182, 72, 144, 40, 48, 100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] namedOrbit3 suffix4

private theorem suffix2 : ExchangeInvariant [81, 138, 73, 146, 109, 182, 72, 144, 40, 48, 100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] := by
  exact invariant_append_named [81, 138] [73, 146, 109, 182, 72, 144, 40, 48, 100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] namedOrbit2 suffix3

private theorem suffix1 : ExchangeInvariant [201, 210, 81, 138, 73, 146, 109, 182, 72, 144, 40, 48, 100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] := by
  exact invariant_append_named [201, 210] [81, 138, 73, 146, 109, 182, 72, 144, 40, 48, 100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] namedOrbit1 suffix2

private theorem suffix0 : ExchangeInvariant [69, 134, 201, 210, 81, 138, 73, 146, 109, 182, 72, 144, 40, 48, 100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] := by
  exact invariant_append_named [69, 134] [201, 210, 81, 138, 73, 146, 109, 182, 72, 144, 40, 48, 100, 164, 9, 18, 65, 130, 233, 242, 193, 194, 96, 160, 1, 2, 36, 4, 192, 0] namedOrbit0 suffix1

private theorem assembled : ExchangeInvariant blocks := suffix0

end

theorem shard_exchange : ∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords blocks) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords blocks) := assembled

#print axioms shard_exchange

end FCP.BFSSFixed52ExchangeChunks.Shard4
