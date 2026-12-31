import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ActiveRange
import diagnostics.Fixed52Generated.P4R000Range
import diagnostics.Fixed52Generated.P4R004Range
import diagnostics.Fixed52Generated.P4R008Range
import diagnostics.Fixed52Generated.P4R012Range
import diagnostics.Fixed52Generated.P4R016Range
import diagnostics.Fixed52Generated.P4R020Range
import diagnostics.Fixed52Generated.P4R024Range
import diagnostics.Fixed52Generated.P4R028Range
import diagnostics.Fixed52Generated.P4R032Range
import diagnostics.Fixed52Generated.P4R036Range
import diagnostics.Fixed52Generated.P4R040Range
import diagnostics.Fixed52Generated.P4R044Range
import diagnostics.Fixed52Generated.P4R048Range
import diagnostics.Fixed52Generated.P4R052Range
import diagnostics.Fixed52Generated.P4R056Range
import diagnostics.Fixed52Generated.P4R060Range
import diagnostics.Fixed52Generated.P4R064Range
import diagnostics.Fixed52Generated.P4R068Range
import diagnostics.Fixed52Generated.P4R072Range
import diagnostics.Fixed52Generated.P4R076Range
import diagnostics.Fixed52Generated.P4R080Range
import diagnostics.Fixed52Generated.P4R084Range
import diagnostics.Fixed52Generated.P4R088Range
import diagnostics.Fixed52Generated.P4R092Range
import diagnostics.Fixed52Generated.P4R096Range
import diagnostics.Fixed52Generated.P4R100Range
import diagnostics.Fixed52Generated.P4R104Range
import diagnostics.Fixed52Generated.P4R108Range
import diagnostics.Fixed52Generated.P4R112Range
import diagnostics.Fixed52Generated.P4R116Range
import diagnostics.Fixed52Generated.P4R120Range
import diagnostics.Fixed52Generated.P4R124Range
import diagnostics.Fixed52Generated.P4R128Range
import diagnostics.Fixed52Generated.P4R132Range
import diagnostics.Fixed52Generated.P4R136Range
import diagnostics.Fixed52Generated.P4R140Range
import diagnostics.Fixed52Generated.P4R144Range
import diagnostics.Fixed52Generated.P4R148Range
import diagnostics.Fixed52Generated.P4R152Range
import diagnostics.Fixed52Generated.P4R156Range
import diagnostics.Fixed52Generated.P4R160Range
import diagnostics.Fixed52Generated.P4R164Range
import diagnostics.Fixed52Generated.P4R168Range
import diagnostics.Fixed52Generated.P4R172Range
import diagnostics.Fixed52Generated.P4R176Range
import diagnostics.Fixed52Generated.P4R180Range
import diagnostics.Fixed52Generated.P4R184Range
import diagnostics.Fixed52Generated.P4R188Range
import diagnostics.Fixed52Generated.P4R192Range
import diagnostics.Fixed52Generated.P4R196Range
import diagnostics.Fixed52Generated.P4R200Range
import diagnostics.Fixed52Generated.P4R204Range
import diagnostics.Fixed52Generated.P4R208Range
import diagnostics.Fixed52Generated.P4R212Range
import diagnostics.Fixed52Generated.P4R216Range
import diagnostics.Fixed52Generated.P4R220Range
import diagnostics.Fixed52Generated.P4R224Range
import diagnostics.Fixed52Generated.P4R228Range
import diagnostics.Fixed52Generated.P4R232Range
import diagnostics.Fixed52Generated.P4R236Range
import diagnostics.Fixed52Generated.P4R240Range
import diagnostics.Fixed52Generated.P4R244Range
import diagnostics.Fixed52Generated.P4R248Range
import diagnostics.Fixed52Generated.P4R252Range

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18G

theorem global_plane4_range0_8 : ActiveBucketRange 4 0 8 :=
  activeBucketRange_join 4 0 4 8
    FCP.BFSSFixed52Independent.Generated.P4R000.range_zero FCP.BFSSFixed52Independent.Generated.P4R004.range_zero

theorem global_plane4_range8_16 : ActiveBucketRange 4 8 16 :=
  activeBucketRange_join 4 8 12 16
    FCP.BFSSFixed52Independent.Generated.P4R008.range_zero FCP.BFSSFixed52Independent.Generated.P4R012.range_zero

theorem global_plane4_range16_24 : ActiveBucketRange 4 16 24 :=
  activeBucketRange_join 4 16 20 24
    FCP.BFSSFixed52Independent.Generated.P4R016.range_zero FCP.BFSSFixed52Independent.Generated.P4R020.range_zero

theorem global_plane4_range24_32 : ActiveBucketRange 4 24 32 :=
  activeBucketRange_join 4 24 28 32
    FCP.BFSSFixed52Independent.Generated.P4R024.range_zero FCP.BFSSFixed52Independent.Generated.P4R028.range_zero

theorem global_plane4_range32_40 : ActiveBucketRange 4 32 40 :=
  activeBucketRange_join 4 32 36 40
    FCP.BFSSFixed52Independent.Generated.P4R032.range_zero FCP.BFSSFixed52Independent.Generated.P4R036.range_zero

theorem global_plane4_range40_48 : ActiveBucketRange 4 40 48 :=
  activeBucketRange_join 4 40 44 48
    FCP.BFSSFixed52Independent.Generated.P4R040.range_zero FCP.BFSSFixed52Independent.Generated.P4R044.range_zero

theorem global_plane4_range48_56 : ActiveBucketRange 4 48 56 :=
  activeBucketRange_join 4 48 52 56
    FCP.BFSSFixed52Independent.Generated.P4R048.range_zero FCP.BFSSFixed52Independent.Generated.P4R052.range_zero

theorem global_plane4_range56_64 : ActiveBucketRange 4 56 64 :=
  activeBucketRange_join 4 56 60 64
    FCP.BFSSFixed52Independent.Generated.P4R056.range_zero FCP.BFSSFixed52Independent.Generated.P4R060.range_zero

theorem global_plane4_range64_72 : ActiveBucketRange 4 64 72 :=
  activeBucketRange_join 4 64 68 72
    FCP.BFSSFixed52Independent.Generated.P4R064.range_zero FCP.BFSSFixed52Independent.Generated.P4R068.range_zero

theorem global_plane4_range72_80 : ActiveBucketRange 4 72 80 :=
  activeBucketRange_join 4 72 76 80
    FCP.BFSSFixed52Independent.Generated.P4R072.range_zero FCP.BFSSFixed52Independent.Generated.P4R076.range_zero

theorem global_plane4_range80_88 : ActiveBucketRange 4 80 88 :=
  activeBucketRange_join 4 80 84 88
    FCP.BFSSFixed52Independent.Generated.P4R080.range_zero FCP.BFSSFixed52Independent.Generated.P4R084.range_zero

theorem global_plane4_range88_96 : ActiveBucketRange 4 88 96 :=
  activeBucketRange_join 4 88 92 96
    FCP.BFSSFixed52Independent.Generated.P4R088.range_zero FCP.BFSSFixed52Independent.Generated.P4R092.range_zero

theorem global_plane4_range96_104 : ActiveBucketRange 4 96 104 :=
  activeBucketRange_join 4 96 100 104
    FCP.BFSSFixed52Independent.Generated.P4R096.range_zero FCP.BFSSFixed52Independent.Generated.P4R100.range_zero

theorem global_plane4_range104_112 : ActiveBucketRange 4 104 112 :=
  activeBucketRange_join 4 104 108 112
    FCP.BFSSFixed52Independent.Generated.P4R104.range_zero FCP.BFSSFixed52Independent.Generated.P4R108.range_zero

theorem global_plane4_range112_120 : ActiveBucketRange 4 112 120 :=
  activeBucketRange_join 4 112 116 120
    FCP.BFSSFixed52Independent.Generated.P4R112.range_zero FCP.BFSSFixed52Independent.Generated.P4R116.range_zero

theorem global_plane4_range120_128 : ActiveBucketRange 4 120 128 :=
  activeBucketRange_join 4 120 124 128
    FCP.BFSSFixed52Independent.Generated.P4R120.range_zero FCP.BFSSFixed52Independent.Generated.P4R124.range_zero

theorem global_plane4_range128_136 : ActiveBucketRange 4 128 136 :=
  activeBucketRange_join 4 128 132 136
    FCP.BFSSFixed52Independent.Generated.P4R128.range_zero FCP.BFSSFixed52Independent.Generated.P4R132.range_zero

theorem global_plane4_range136_144 : ActiveBucketRange 4 136 144 :=
  activeBucketRange_join 4 136 140 144
    FCP.BFSSFixed52Independent.Generated.P4R136.range_zero FCP.BFSSFixed52Independent.Generated.P4R140.range_zero

theorem global_plane4_range144_152 : ActiveBucketRange 4 144 152 :=
  activeBucketRange_join 4 144 148 152
    FCP.BFSSFixed52Independent.Generated.P4R144.range_zero FCP.BFSSFixed52Independent.Generated.P4R148.range_zero

theorem global_plane4_range152_160 : ActiveBucketRange 4 152 160 :=
  activeBucketRange_join 4 152 156 160
    FCP.BFSSFixed52Independent.Generated.P4R152.range_zero FCP.BFSSFixed52Independent.Generated.P4R156.range_zero

theorem global_plane4_range160_168 : ActiveBucketRange 4 160 168 :=
  activeBucketRange_join 4 160 164 168
    FCP.BFSSFixed52Independent.Generated.P4R160.range_zero FCP.BFSSFixed52Independent.Generated.P4R164.range_zero

theorem global_plane4_range168_176 : ActiveBucketRange 4 168 176 :=
  activeBucketRange_join 4 168 172 176
    FCP.BFSSFixed52Independent.Generated.P4R168.range_zero FCP.BFSSFixed52Independent.Generated.P4R172.range_zero

theorem global_plane4_range176_184 : ActiveBucketRange 4 176 184 :=
  activeBucketRange_join 4 176 180 184
    FCP.BFSSFixed52Independent.Generated.P4R176.range_zero FCP.BFSSFixed52Independent.Generated.P4R180.range_zero

theorem global_plane4_range184_192 : ActiveBucketRange 4 184 192 :=
  activeBucketRange_join 4 184 188 192
    FCP.BFSSFixed52Independent.Generated.P4R184.range_zero FCP.BFSSFixed52Independent.Generated.P4R188.range_zero

theorem global_plane4_range192_200 : ActiveBucketRange 4 192 200 :=
  activeBucketRange_join 4 192 196 200
    FCP.BFSSFixed52Independent.Generated.P4R192.range_zero FCP.BFSSFixed52Independent.Generated.P4R196.range_zero

theorem global_plane4_range200_208 : ActiveBucketRange 4 200 208 :=
  activeBucketRange_join 4 200 204 208
    FCP.BFSSFixed52Independent.Generated.P4R200.range_zero FCP.BFSSFixed52Independent.Generated.P4R204.range_zero

theorem global_plane4_range208_216 : ActiveBucketRange 4 208 216 :=
  activeBucketRange_join 4 208 212 216
    FCP.BFSSFixed52Independent.Generated.P4R208.range_zero FCP.BFSSFixed52Independent.Generated.P4R212.range_zero

theorem global_plane4_range216_224 : ActiveBucketRange 4 216 224 :=
  activeBucketRange_join 4 216 220 224
    FCP.BFSSFixed52Independent.Generated.P4R216.range_zero FCP.BFSSFixed52Independent.Generated.P4R220.range_zero

theorem global_plane4_range224_232 : ActiveBucketRange 4 224 232 :=
  activeBucketRange_join 4 224 228 232
    FCP.BFSSFixed52Independent.Generated.P4R224.range_zero FCP.BFSSFixed52Independent.Generated.P4R228.range_zero

theorem global_plane4_range232_240 : ActiveBucketRange 4 232 240 :=
  activeBucketRange_join 4 232 236 240
    FCP.BFSSFixed52Independent.Generated.P4R232.range_zero FCP.BFSSFixed52Independent.Generated.P4R236.range_zero

theorem global_plane4_range240_248 : ActiveBucketRange 4 240 248 :=
  activeBucketRange_join 4 240 244 248
    FCP.BFSSFixed52Independent.Generated.P4R240.range_zero FCP.BFSSFixed52Independent.Generated.P4R244.range_zero

theorem global_plane4_range248_256 : ActiveBucketRange 4 248 256 :=
  activeBucketRange_join 4 248 252 256
    FCP.BFSSFixed52Independent.Generated.P4R248.range_zero FCP.BFSSFixed52Independent.Generated.P4R252.range_zero

theorem global_plane4_range0_16 : ActiveBucketRange 4 0 16 :=
  activeBucketRange_join 4 0 8 16
    global_plane4_range0_8 global_plane4_range8_16

theorem global_plane4_range16_32 : ActiveBucketRange 4 16 32 :=
  activeBucketRange_join 4 16 24 32
    global_plane4_range16_24 global_plane4_range24_32

theorem global_plane4_range32_48 : ActiveBucketRange 4 32 48 :=
  activeBucketRange_join 4 32 40 48
    global_plane4_range32_40 global_plane4_range40_48

theorem global_plane4_range48_64 : ActiveBucketRange 4 48 64 :=
  activeBucketRange_join 4 48 56 64
    global_plane4_range48_56 global_plane4_range56_64

theorem global_plane4_range64_80 : ActiveBucketRange 4 64 80 :=
  activeBucketRange_join 4 64 72 80
    global_plane4_range64_72 global_plane4_range72_80

theorem global_plane4_range80_96 : ActiveBucketRange 4 80 96 :=
  activeBucketRange_join 4 80 88 96
    global_plane4_range80_88 global_plane4_range88_96

theorem global_plane4_range96_112 : ActiveBucketRange 4 96 112 :=
  activeBucketRange_join 4 96 104 112
    global_plane4_range96_104 global_plane4_range104_112

theorem global_plane4_range112_128 : ActiveBucketRange 4 112 128 :=
  activeBucketRange_join 4 112 120 128
    global_plane4_range112_120 global_plane4_range120_128

theorem global_plane4_range128_144 : ActiveBucketRange 4 128 144 :=
  activeBucketRange_join 4 128 136 144
    global_plane4_range128_136 global_plane4_range136_144

theorem global_plane4_range144_160 : ActiveBucketRange 4 144 160 :=
  activeBucketRange_join 4 144 152 160
    global_plane4_range144_152 global_plane4_range152_160

theorem global_plane4_range160_176 : ActiveBucketRange 4 160 176 :=
  activeBucketRange_join 4 160 168 176
    global_plane4_range160_168 global_plane4_range168_176

theorem global_plane4_range176_192 : ActiveBucketRange 4 176 192 :=
  activeBucketRange_join 4 176 184 192
    global_plane4_range176_184 global_plane4_range184_192

theorem global_plane4_range192_208 : ActiveBucketRange 4 192 208 :=
  activeBucketRange_join 4 192 200 208
    global_plane4_range192_200 global_plane4_range200_208

theorem global_plane4_range208_224 : ActiveBucketRange 4 208 224 :=
  activeBucketRange_join 4 208 216 224
    global_plane4_range208_216 global_plane4_range216_224

theorem global_plane4_range224_240 : ActiveBucketRange 4 224 240 :=
  activeBucketRange_join 4 224 232 240
    global_plane4_range224_232 global_plane4_range232_240

theorem global_plane4_range240_256 : ActiveBucketRange 4 240 256 :=
  activeBucketRange_join 4 240 248 256
    global_plane4_range240_248 global_plane4_range248_256

theorem global_plane4_range0_32 : ActiveBucketRange 4 0 32 :=
  activeBucketRange_join 4 0 16 32
    global_plane4_range0_16 global_plane4_range16_32

theorem global_plane4_range32_64 : ActiveBucketRange 4 32 64 :=
  activeBucketRange_join 4 32 48 64
    global_plane4_range32_48 global_plane4_range48_64

theorem global_plane4_range64_96 : ActiveBucketRange 4 64 96 :=
  activeBucketRange_join 4 64 80 96
    global_plane4_range64_80 global_plane4_range80_96

theorem global_plane4_range96_128 : ActiveBucketRange 4 96 128 :=
  activeBucketRange_join 4 96 112 128
    global_plane4_range96_112 global_plane4_range112_128

theorem global_plane4_range128_160 : ActiveBucketRange 4 128 160 :=
  activeBucketRange_join 4 128 144 160
    global_plane4_range128_144 global_plane4_range144_160

theorem global_plane4_range160_192 : ActiveBucketRange 4 160 192 :=
  activeBucketRange_join 4 160 176 192
    global_plane4_range160_176 global_plane4_range176_192

theorem global_plane4_range192_224 : ActiveBucketRange 4 192 224 :=
  activeBucketRange_join 4 192 208 224
    global_plane4_range192_208 global_plane4_range208_224

theorem global_plane4_range224_256 : ActiveBucketRange 4 224 256 :=
  activeBucketRange_join 4 224 240 256
    global_plane4_range224_240 global_plane4_range240_256

theorem global_plane4_range0_64 : ActiveBucketRange 4 0 64 :=
  activeBucketRange_join 4 0 32 64
    global_plane4_range0_32 global_plane4_range32_64

theorem global_plane4_range64_128 : ActiveBucketRange 4 64 128 :=
  activeBucketRange_join 4 64 96 128
    global_plane4_range64_96 global_plane4_range96_128

theorem global_plane4_range128_192 : ActiveBucketRange 4 128 192 :=
  activeBucketRange_join 4 128 160 192
    global_plane4_range128_160 global_plane4_range160_192

theorem global_plane4_range192_256 : ActiveBucketRange 4 192 256 :=
  activeBucketRange_join 4 192 224 256
    global_plane4_range192_224 global_plane4_range224_256

theorem global_plane4_range0_128 : ActiveBucketRange 4 0 128 :=
  activeBucketRange_join 4 0 64 128
    global_plane4_range0_64 global_plane4_range64_128

theorem global_plane4_range128_256 : ActiveBucketRange 4 128 256 :=
  activeBucketRange_join 4 128 192 256
    global_plane4_range128_192 global_plane4_range192_256

theorem global_plane4_range0_256 : ActiveBucketRange 4 0 256 :=
  activeBucketRange_join 4 0 128 256
    global_plane4_range0_128 global_plane4_range128_256

#print axioms global_plane4_range0_256

end
end FCP.BFSSFixed52Independent
